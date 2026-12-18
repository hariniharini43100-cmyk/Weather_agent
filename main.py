#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Weather and News Report  -  single file, standard library only (Python 3.9+)

Flow of every run
  1. Open-Meteo (no API key)  -> current, hourly and daily weather for the exact coordinates
  2. Open-Meteo Air Quality   -> AQI (optional, skipped if unavailable)
  3. Google News RSS (no key) -> top 2 India headlines and top 2 International headlines
  4. HTML + plain text email  -> clean table layout, sent through Gmail SMTP
  5. Scheduler                -> report is prepared PREPARE_LEAD_SECONDS before the scheduled time
                                 and released at the exact second.

Usage
  python app.py                 interactive menu
  python app.py --schedule      start the scheduler directly (for autostart / services)
  python app.py --now           build and send one report immediately
  python app.py --preview       print the report in console only
  python app.py --smtp-test     test the Gmail login only
"""

import argparse
import getpass
import html
import http.client
import json
import os
import re
import smtplib
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, time as dt_time, timedelta
from email.message import EmailMessage
from email.utils import formataddr, formatdate, make_msgid

try:
    from zoneinfo import ZoneInfo
except Exception:  # pragma: no cover
    ZoneInfo = None

# =============================================================================
# CONFIGURATION  (edit this block only)
# =============================================================================

# ---- Exact place (decimal degrees) ------------------------------------------
LOCATION_NAME = "My Location"        # label shown in the email
LATITUDE = 12.971600                 # CHANGE to your latitude
LONGITUDE = 77.594600                # CHANGE to your longitude

# ---- Schedule ---------------------------------------------------------------
# "HH:MM" or "HH:MM:SS", 24 hour clock. Seconds give you exact-second delivery.
SCHEDULE_TIMES = ["06:30:00", "17:30:00"]
TIMEZONE = ""                        # e.g. "Asia/Kolkata". Empty = this computer's local time zone
PREPARE_LEAD_SECONDS = 75            # data + SMTP login are prepared this early, then held

# ---- Gmail SMTP -------------------------------------------------------------
# Use a Google App Password (Google Account > Security > 2-Step Verification > App passwords).
GMAIL_ADDRESS = os.environ.get("GMAIL_ADDRESS", "tmenagatmenaga0@gmail.com")
GMAIL_APP_PASSWORD = os.environ.get("GMAIL_APP_PASSWORD", "scur hpes lknt irwi")
SENDER_NAME = "Weather Report"
RECEIVERS = ["tmenagatmenaga0@gmail.com"]  # one or more addresses
SMTP_HOST = "smtp.gmail.com"
SMTP_SECURITY = "starttls"           # "starttls" (port 587) or "ssl" (port 465)

# ---- Report detail ----------------------------------------------------------
HOURLY_WINDOW = 12                   # hours shown in the hourly table
DAILY_WINDOW = 3                     # days shown in the daily table

# ---- News -------------------------------------------------------------------
NEWS_PER_REGION = 2                  # top N headlines for India and for International
NEWS_INDIA_URL = ("https://news.google.com/rss/search?q="+ urllib.parse.quote("weather India OR rain India OR monsoon India OR heatwave India when:1d")+ "&hl=en-IN&gl=IN&ceid=IN:en")
NEWS_WORLD_URL = ("https://news.google.com/rss/search?q="+ urllib.parse.quote("weather world OR rain world OR storm world OR heatwave world when:1d")+ "&hl=en-IN&gl=IN&ceid=IN:en")

# =============================================================================
# END OF CONFIGURATION
# =============================================================================

APP_NAME = "Weather Report"
METEO_URL = "https://api.open-meteo.com/v1/forecast"
AQI_URL = "https://air-quality-api.open-meteo.com/v1/air-quality"
USER_AGENT = "WeatherReport/1.0 (python-urllib)"

SSL_CTX = ssl.create_default_context()

try:
    TZ = ZoneInfo(TIMEZONE) if (TIMEZONE and ZoneInfo) else None
except Exception:
    TZ = None
    print("Warning: unknown TIMEZONE '%s'. Using this computer's local time zone." % TIMEZONE)

try:
    sys.stdout.reconfigure(errors="replace")
except Exception:
    pass

WMO = {
    0: "Clear sky", 1: "Mainly clear", 2: "Partly cloudy", 3: "Overcast",
    45: "Fog", 48: "Rime fog", 51: "Light drizzle", 53: "Moderate drizzle", 55: "Dense drizzle",
    56: "Light freezing drizzle", 57: "Dense freezing drizzle", 61: "Slight rain", 63: "Moderate rain",
    65: "Heavy rain", 66: "Light freezing rain", 67: "Heavy freezing rain", 71: "Slight snow",
    73: "Moderate snow", 75: "Heavy snow", 77: "Snow grains", 80: "Slight rain showers",
    81: "Moderate rain showers", 82: "Violent rain showers", 85: "Slight snow showers",
    86: "Heavy snow showers", 95: "Thunderstorm", 96: "Thunderstorm with slight hail",
    99: "Thunderstorm with heavy hail",
}

# =============================================================================
# Small utilities
# =============================================================================


def now():
    return datetime.now(TZ) if TZ else datetime.now().astimezone()


def log(msg):
    print("[%s] %s" % (now().strftime("%Y-%m-%d %H:%M:%S"), msg), flush=True)


def hr(char="-", width=72):
    print(char * width)


def num(v, default=0.0):
    try:
        return float(v)
    except (TypeError, ValueError):
        return default


def fmt(v, suffix="", nd=0, dash="-"):
    if v is None:
        return dash
    try:
        return ("%." + str(nd) + "f") % float(v) + suffix
    except (TypeError, ValueError):
        return str(v) + suffix


def compass(deg):
    if deg is None:
        return "-"
    names = ["N", "NNE", "NE", "ENE", "E", "ESE", "SE", "SSE", "S", "SSW", "SW", "WSW", "W", "WNW", "NW", "NNW"]
    return names[int((float(deg) / 22.5) + 0.5) % 16]


def wmo(code):
    try:
        return WMO.get(int(code), "Code %s" % code)
    except (TypeError, ValueError):
        return "-"


def aqi_label(v):
    if v is None:
        return "-"
    v = float(v)
    for limit, name in ((50, "Good"), (100, "Moderate"), (150, "Unhealthy for sensitive groups"),
                        (200, "Unhealthy"), (300, "Very unhealthy")):
        if v <= limit:
            return name
    return "Hazardous"


def uv_label(v):
    v = num(v)
    if v < 3:
        return "Low"
    if v < 6:
        return "Moderate"
    if v < 8:
        return "High"
    if v < 11:
        return "Very high"
    return "Extreme"


_EMOJI_RE = re.compile("[\U0001F000-\U0001FAFF\u2600-\u27BF\uFE0F\u200D]")


def clean(text):
    """Remove emojis and collapse whitespace so the email stays strictly professional."""
    if text is None:
        return ""
    text = _EMOJI_RE.sub("", str(text))
    return re.sub(r"\s+", " ", text).strip()


class ApiError(Exception):
    def __init__(self, message, status=None):
        super().__init__(message)
        self.status = status


def http_json(url, headers=None, timeout=30, retries=3):
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    host = urllib.parse.urlparse(url).netloc
    attempts = max(1, int(retries))
    last = None
    for attempt in range(1, attempts + 1):
        try:
            req = urllib.request.Request(url, headers=hdrs, method="GET")
            with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            try:
                detail = e.read().decode("utf-8", "replace")[:400]
            except Exception:
                detail = str(e)
            last = ApiError("HTTP %s from %s: %s" % (e.code, host, detail), e.code)
            if e.code in (429, 500, 502, 503, 504) and attempt < attempts:
                time.sleep(2 * attempt)
                continue
            raise last
        except (urllib.error.URLError, http.client.HTTPException, TimeoutError, ConnectionError, OSError) as e:
            last = ApiError("Network error contacting %s: %s" % (host, e))
            if attempt < attempts:
                time.sleep(2 * attempt)
                continue
            raise last
        except (UnicodeDecodeError, json.JSONDecodeError) as e:
            raise ApiError("Invalid JSON from %s: %s" % (host, e))
    raise last or ApiError("Request to %s failed" % host)


# =============================================================================
# Step 1: weather (Open-Meteo)
# =============================================================================


def fetch_weather():
    params = {
        "latitude": "%.6f" % LATITUDE,
        "longitude": "%.6f" % LONGITUDE,
        "current": "temperature_2m,relative_humidity_2m,apparent_temperature,is_day,precipitation,weather_code,"
                   "cloud_cover,pressure_msl,wind_speed_10m,wind_direction_10m,wind_gusts_10m",
        "hourly": "temperature_2m,apparent_temperature,precipitation_probability,precipitation,weather_code,"
                  "wind_speed_10m,wind_gusts_10m,visibility,uv_index",
        "daily": "weather_code,temperature_2m_max,temperature_2m_min,precipitation_sum,"
                 "precipitation_probability_max,uv_index_max,sunrise,sunset,wind_speed_10m_max",
        "timezone": "auto",
        "forecast_days": max(DAILY_WINDOW, 3),
        "wind_speed_unit": "kmh",
        "temperature_unit": "celsius",
        "precipitation_unit": "mm",
    }
    return http_json(METEO_URL + "?" + urllib.parse.urlencode(params))


def fetch_air_quality():
    params = {
        "latitude": "%.6f" % LATITUDE,
        "longitude": "%.6f" % LONGITUDE,
        "current": "us_aqi,pm2_5,pm10",
        "timezone": "auto",
    }
    try:
        return http_json(AQI_URL + "?" + urllib.parse.urlencode(params), retries=2).get("current")
    except ApiError as e:
        log("Air quality unavailable, continuing without it (%s)" % str(e)[:120])
        return None


def build_snapshot():
    w = fetch_weather()
    if w.get("error"):
        raise ApiError("Open-Meteo error: %s" % w.get("reason", "unknown error"))
    aq = fetch_air_quality()
    cur, hourly, daily = w["current"], w["hourly"], w["daily"]

    times = hourly["time"]
    cur_key = cur["time"][:13]
    start = next((i for i, t in enumerate(times) if t[:13] >= cur_key), 0)
    end = min(start + HOURLY_WINDOW, len(times))

    hours = []
    for i in range(start, end):
        hours.append({
            "time": times[i][11:16],
            "condition": wmo(hourly["weather_code"][i]),
            "temp_c": hourly["temperature_2m"][i],
            "feels_c": hourly["apparent_temperature"][i],
            "rain_prob_pct": hourly["precipitation_probability"][i],
            "rain_mm": hourly["precipitation"][i],
            "wind_kmh": hourly["wind_speed_10m"][i],
            "gust_kmh": hourly["wind_gusts_10m"][i],
            "visibility_m": hourly["visibility"][i],
            "uv": hourly["uv_index"][i],
        })

    days = []
    for i in range(min(DAILY_WINDOW, len(daily["time"]))):
        d = datetime.strptime(daily["time"][i], "%Y-%m-%d")
        days.append({
            "date": d.strftime("%a %d %b"),
            "condition": wmo(daily["weather_code"][i]),
            "min_c": daily["temperature_2m_min"][i],
            "max_c": daily["temperature_2m_max"][i],
            "rain_prob_pct": daily["precipitation_probability_max"][i],
            "rain_mm": daily["precipitation_sum"][i],
            "uv_max": daily["uv_index_max"][i],
            "wind_max_kmh": daily["wind_speed_10m_max"][i],
            "sunrise": (daily["sunrise"][i] or "")[11:16] or "-",
            "sunset": (daily["sunset"][i] or "")[11:16] or "-",
        })

    return {
        "location": LOCATION_NAME,
        "latitude": LATITUDE,
        "longitude": LONGITUDE,
        "grid_elevation_m": w.get("elevation"),
        "timezone": w.get("timezone"),
        "observed_at": cur["time"].replace("T", " "),
        "current": {
            "condition": wmo(cur["weather_code"]),
            "is_day": bool(cur.get("is_day")),
            "temp_c": cur["temperature_2m"],
            "feels_c": cur["apparent_temperature"],
            "humidity_pct": cur["relative_humidity_2m"],
            "rain_mm": cur["precipitation"],
            "cloud_pct": cur["cloud_cover"],
            "pressure_hpa": cur["pressure_msl"],
            "wind_kmh": cur["wind_speed_10m"],
            "wind_dir": compass(cur["wind_direction_10m"]),
            "gust_kmh": cur["wind_gusts_10m"],
            "uv_now": hours[0]["uv"] if hours else None,
        },
        "air_quality": ({
            "us_aqi": aq.get("us_aqi"), "category": aqi_label(aq.get("us_aqi")),
            "pm2_5": aq.get("pm2_5"), "pm10": aq.get("pm10"),
        } if aq else None),
        "hours": hours,
        "days": days,
        "news": fetch_news_bundle(),
    }


# =============================================================================
# Step 2: news (Google News RSS, no API key)
# =============================================================================


def fetch_news(url, count):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30, context=SSL_CTX) as resp:
        root = ET.fromstring(resp.read())
    items = []
    for node in root.iter("item"):
        title = clean(node.findtext("title") or "")
        source = clean(node.findtext("source") or "")
        # Google News titles look like "Headline - Source"; drop the suffix since source is shown separately
        if source and title.endswith(" - " + source):
            title = title[:-(len(source) + 3)]
        if title:
            items.append({"title": title, "source": source})
        if len(items) >= count:
            break
    return items


def fetch_news_bundle():
    out = {"india": [], "world": []}
    for key, url in (("india", NEWS_INDIA_URL), ("world", NEWS_WORLD_URL)):
        try:
            out[key] = fetch_news(url, NEWS_PER_REGION)
        except Exception as e:
            log("News (%s) unavailable, continuing without it (%s)" % (key, str(e)[:120]))
    return out


# =============================================================================
# Step 3: email template (tables only, neutral palette, no emojis)
# =============================================================================

C_TEXT, C_MUTED, C_BORDER = "#2f3337", "#6b7280", "#d5d9dd"
C_HEAD, C_BAND, C_PAGE, C_CARD = "#eceff1", "#f6f7f8", "#f3f4f5", "#ffffff"
FONT = "font-family:Arial,Helvetica,sans-serif;"
E = html.escape


def _td(content, bold=False, bg=None, align="left", width=None, colspan=None, muted=False, size=13):
    style = "%sfont-size:%dpx;color:%s;padding:7px 10px;border:1px solid %s;text-align:%s;vertical-align:top;line-height:1.4;" % (
        FONT, size, C_MUTED if muted else C_TEXT, C_BORDER, align)
    if bold:
        style += "font-weight:bold;"
    if bg:
        style += "background:%s;" % bg
    if width:
        style += "width:%s;" % width
    return "<td%s style=\"%s\">%s</td>" % ((" colspan=\"%d\"" % colspan) if colspan else "", style, E(str(content)))


def section(title, header, rows, widths=None, aligns=None, bold_first_col=False, header_row=True):
    ncols = len(rows[0]) if rows else (len(header) if header else 1)
    aligns = aligns or ["left"] * ncols
    widths = widths or [None] * ncols
    out = ["<table role=\"presentation\" width=\"100%\" cellpadding=\"0\" cellspacing=\"0\" style=\"border-collapse:collapse;margin-top:18px;\">"]
    out.append("<tr><td colspan=\"%d\" style=\"%sfont-size:13px;font-weight:bold;letter-spacing:0.4px;color:%s;background:%s;padding:8px 10px;border:1px solid %s;\">%s</td></tr>"
               % (ncols, FONT, C_TEXT, C_HEAD, C_BORDER, E(title.upper())))
    if header and header_row:
        out.append("<tr>" + "".join(_td(h, bold=True, bg=C_BAND, align=aligns[i], width=widths[i], size=12) for i, h in enumerate(header)) + "</tr>")
    for r in rows:
        cells = []
        for i, v in enumerate(r):
            cells.append(_td(v, bold=(bold_first_col and i == 0), bg=(C_BAND if (bold_first_col and i == 0) else None),
                             align=aligns[i], width=widths[i]))
        out.append("<tr>" + "".join(cells) + "</tr>")
    out.append("</table>")
    return "\n".join(out)


def build_rows(snap):
    c, aq = snap["current"], snap["air_quality"]
    current_rows = [
        ["Condition", c["condition"], "Temperature", fmt(c["temp_c"], " C", 1)],
        ["Feels like", fmt(c["feels_c"], " C", 1), "Humidity", fmt(c["humidity_pct"], " %")],
        ["Wind", "%s km/h %s" % (fmt(c["wind_kmh"], nd=0), c["wind_dir"]), "Gusts", fmt(c["gust_kmh"], " km/h")],
        ["Rain now", fmt(c["rain_mm"], " mm", 1), "Cloud cover", fmt(c["cloud_pct"], " %")],
        ["Pressure", fmt(c["pressure_hpa"], " hPa"), "UV index (now)", "%s (%s)" % (fmt(c["uv_now"], nd=1), uv_label(c["uv_now"]))],
        ["Air quality (US AQI)", ("%s (%s)" % (fmt(aq["us_aqi"]), aq["category"])) if aq else "Not available",
         "PM2.5 / PM10", ("%s / %s ug/m3" % (fmt(aq["pm2_5"], nd=1), fmt(aq["pm10"], nd=1))) if aq else "-"],
    ]
    hourly_rows = [[h["time"], h["condition"], fmt(h["temp_c"], nd=1), fmt(h["feels_c"], nd=1),
                    fmt(h["rain_prob_pct"], " %"), fmt(h["rain_mm"], nd=1),
                    "%s / %s" % (fmt(h["wind_kmh"]), fmt(h["gust_kmh"])), fmt(h["uv"], nd=1)] for h in snap["hours"]]
    daily_rows = [[d["date"], d["condition"], "%s / %s" % (fmt(d["min_c"]), fmt(d["max_c"])),
                   fmt(d["rain_prob_pct"], " %"), fmt(d["rain_mm"], nd=1), fmt(d["uv_max"], nd=1),
                   "%s / %s" % (d["sunrise"], d["sunset"])] for d in snap["days"]]
    return current_rows, hourly_rows, daily_rows


def news_rows(items):
    if not items:
        return [["No headlines available right now", "-"]]
    return [[x["title"], x["source"] or "-"] for x in items]


def render_html(snap, scheduled_label):
    current_rows, hourly_rows, daily_rows = build_rows(snap)
    news = snap.get("news", {})
    parts = []
    parts.append("<!DOCTYPE html><html><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"></head>")
    parts.append("<body style=\"margin:0;padding:0;background:%s;\">" % C_PAGE)
    parts.append("<table role=\"presentation\" width=\"100%%\" cellpadding=\"0\" cellspacing=\"0\" style=\"background:%s;\"><tr><td align=\"center\" style=\"padding:24px 10px;\">" % C_PAGE)
    parts.append("<table role=\"presentation\" width=\"680\" cellpadding=\"0\" cellspacing=\"0\" style=\"width:100%%;max-width:680px;background:%s;border:1px solid %s;\"><tr><td style=\"padding:24px;\">" % (C_CARD, C_BORDER))

    parts.append("<div style=\"%sfont-size:20px;font-weight:bold;color:%s;\">Weather Report</div>" % (FONT, C_TEXT))
    parts.append("<div style=\"%sfont-size:13px;color:%s;margin-top:4px;\">%s</div>" % (FONT, C_MUTED, E("%s  |  %.5f, %.5f  |  Elevation %s m" % (
        snap["location"], snap["latitude"], snap["longitude"], fmt(snap["grid_elevation_m"])))))
    parts.append("<div style=\"%sfont-size:13px;color:%s;margin-top:2px;\">%s</div>" % (FONT, C_MUTED, E(
        "Observation: %s (%s)  |  Scheduled delivery: %s" % (snap["observed_at"], snap["timezone"], scheduled_label))))

    parts.append(section("Current conditions", None, current_rows, widths=["22%", "28%", "22%", "28%"]))
    parts.append(section("Next %d hours" % len(snap["hours"]),
                         ["Time", "Condition", "Temp C", "Feels C", "Rain %", "Rain mm", "Wind / Gust km/h", "UV"],
                         hourly_rows, widths=["9%", "27%", "9%", "9%", "9%", "10%", "18%", "9%"],
                         aligns=["left", "left", "right", "right", "right", "right", "right", "right"]))
    parts.append(section("Daily outlook", ["Day", "Condition", "Min / Max C", "Rain %", "Rain mm", "UV max", "Sunrise / Sunset"],
                         daily_rows, widths=["16%", "26%", "14%", "9%", "10%", "9%", "16%"],
                         aligns=["left", "left", "right", "right", "right", "right", "right"]))
    parts.append(section("Top news - India", ["Headline", "Source"], news_rows(news.get("india", [])), widths=["80%", "20%"]))
    parts.append(section("Top news - International", ["Headline", "Source"], news_rows(news.get("world", [])), widths=["80%", "20%"]))

    parts.append("<div style=\"%sfont-size:11px;color:%s;margin-top:20px;border-top:1px solid %s;padding-top:10px;line-height:1.5;\">%s</div>" % (
        FONT, C_MUTED, C_BORDER,
        E("Data: Open-Meteo (weather and air quality) and Google News (headlines) for the given coordinates.")))
    parts.append("</td></tr></table></td></tr></table></body></html>")
    return "\n".join(parts)


def _news_text(items):
    if not items:
        return ["  No headlines available right now"]
    return ["  %d. %s (%s)" % (i, x["title"], x["source"] or "-") for i, x in enumerate(items, 1)]


def render_text(snap, scheduled_label):
    current_rows, hourly_rows, daily_rows = build_rows(snap)
    news = snap.get("news", {})
    L = []
    L.append("WEATHER REPORT")
    L.append("%s | %.5f, %.5f" % (snap["location"], snap["latitude"], snap["longitude"]))
    L.append("Observation: %s (%s) | Scheduled delivery: %s" % (snap["observed_at"], snap["timezone"], scheduled_label))
    L.append("")
    L.append("CURRENT CONDITIONS")
    for a, b, c, d in current_rows:
        L.append("  %-22s %-26s %-18s %s" % (a, b, c, d))
    L.append("")
    L.append("NEXT %d HOURS" % len(hourly_rows))
    L.append("  %-6s %-26s %7s %7s %6s %7s %12s %4s" % ("Time", "Condition", "Temp", "Feels", "Rain%", "Rain mm", "Wind/Gust", "UV"))
    for r in hourly_rows:
        L.append("  %-6s %-26s %7s %7s %6s %7s %12s %4s" % tuple(r))
    L.append("")
    L.append("DAILY OUTLOOK")
    for r in daily_rows:
        L.append("  %-11s %-26s min/max %-8s rain %-6s %s mm  UV %s  sun %s" % tuple(r))
    L.append("")
    L.append("TOP NEWS - INDIA")
    L += _news_text(news.get("india", []))
    L.append("")
    L.append("TOP NEWS - INTERNATIONAL")
    L += _news_text(news.get("world", []))
    L.append("")
    L.append("Data: Open-Meteo (weather), Google News (headlines).")
    return "\n".join(L)


def build_message(snap, scheduled_dt):
    label = scheduled_dt.strftime("%Y-%m-%d %H:%M:%S") if scheduled_dt else "on demand"
    sender = GMAIL_ADDRESS.strip()
    recips = [r.strip() for r in RECEIVERS if isinstance(r, str) and r.strip()]
    msg = EmailMessage()
    msg["From"] = formataddr((SENDER_NAME, sender))
    msg["To"] = ", ".join(recips)
    msg["Subject"] = "Weather Report - %s - %s" % (snap["location"], (scheduled_dt or now()).strftime("%d %b %Y %H:%M"))
    msg["Message-ID"] = make_msgid(domain="weather-agent.local")
    msg.set_content(render_text(snap, label))
    msg.add_alternative(render_html(snap, label), subtype="html")
    return msg


# =============================================================================
# Step 4: Gmail SMTP
# =============================================================================


def mail_config_ok():
    addr = (GMAIL_ADDRESS or "").strip()
    pwd = (GMAIL_APP_PASSWORD or "").strip()
    recips = [r.strip() for r in (RECEIVERS or []) if isinstance(r, str) and r.strip()]
    return bool(
        "@" in addr
        and "your_email" not in addr.lower()
        and pwd
        and "xxxx" not in pwd.lower()
        and recips
        and len(recips) == len(RECEIVERS)
        and all("@" in r and r.lower() != "receiver@example.com" for r in recips)
    )


class Mailer:
    def __init__(self):
        self.conn = None

    def connect(self):
        self.close()
        pwd = GMAIL_APP_PASSWORD.replace(" ", "")
        if SMTP_SECURITY.lower() == "ssl":
            c = smtplib.SMTP_SSL(SMTP_HOST, 465, timeout=30, context=SSL_CTX)
        else:
            c = smtplib.SMTP(SMTP_HOST, 587, timeout=30)
            c.ehlo()
            c.starttls(context=SSL_CTX)
            c.ehlo()
        try:
            c.login(GMAIL_ADDRESS.strip(), pwd)
        except smtplib.SMTPAuthenticationError:
            c.close()
            raise RuntimeError("Gmail rejected the login. Use a 16-character Google App Password "
                               "(2-Step Verification must be on), not your normal password.")
        self.conn = c

    def send(self, msg):
        last = None
        for attempt in range(1, 4):
            try:
                if self.conn is None:
                    self.connect()
                if "Date" in msg:
                    del msg["Date"]
                msg["Date"] = formatdate(localtime=True)
                recips = [r.strip() for r in RECEIVERS if isinstance(r, str) and r.strip()]
                self.conn.send_message(msg, from_addr=GMAIL_ADDRESS.strip(), to_addrs=recips)
                return
            except RuntimeError:
                raise
            except (smtplib.SMTPException, OSError) as e:
                last = e
                log("SMTP send attempt %d failed (%s)" % (attempt, e))
                self.close()
                if attempt < 3:
                    time.sleep(3)
        raise RuntimeError("Email could not be sent: %s" % last)

    def close(self):
        if self.conn is not None:
            try:
                self.conn.quit()
            except Exception:
                pass
        self.conn = None


def test_smtp():
    if not mail_config_ok():
        print("Mail settings are incomplete. Edit GMAIL_ADDRESS, GMAIL_APP_PASSWORD and RECEIVERS.")
        return False
    m = Mailer()
    try:
        log("Connecting to %s ..." % SMTP_HOST)
        m.connect()
        log("Gmail login successful for %s" % GMAIL_ADDRESS)
        return True
    except Exception as e:
        print("SMTP test failed: %s" % e)
        return False
    finally:
        m.close()


# =============================================================================
# Report pipeline and precise scheduler
# =============================================================================


def config_problems(need_mail=True):
    p = []
    if not (-90 <= LATITUDE <= 90 and -180 <= LONGITUDE <= 180):
        p.append("LATITUDE / LONGITUDE are out of range.")
    if need_mail and not mail_config_ok():
        p.append("Gmail settings are incomplete (GMAIL_ADDRESS, GMAIL_APP_PASSWORD, RECEIVERS).")
    return p


def run_report(scheduled_dt=None, send=True):
    """Fetch weather + news -> build -> (hold until scheduled_dt) -> send. Returns True on success."""
    mailer = None
    try:
        problems = config_problems(need_mail=send)
        if problems:
            raise RuntimeError(" ".join(problems))
        log("Fetching weather and news for %.5f, %.5f ..." % (LATITUDE, LONGITUDE))
        snap = build_snapshot()
        log("Weather and news received (observation %s)" % snap["observed_at"])
        if not send:
            print_console_report(snap)
            return True
        msg = build_message(snap, scheduled_dt)
        mailer = Mailer()
        log("Opening Gmail connection ...")
        mailer.connect()
        if scheduled_dt is not None:
            remaining = (scheduled_dt - now()).total_seconds()
            if remaining > 0:
                log("Report ready. Holding until %s" % scheduled_dt.strftime("%H:%M:%S"))
                wait_until(scheduled_dt, "Releasing email in")
            else:
                log("Prepared %.1fs after the scheduled time, sending immediately" % -remaining)
        mailer.send(msg)
        drift = (now() - scheduled_dt).total_seconds() if scheduled_dt else 0.0
        log("Email sent to %s%s" % (", ".join(RECEIVERS), ("  (offset %+.2fs from schedule)" % drift) if scheduled_dt else ""))
        return True
    except Exception as e:
        log("Run failed: %s" % e)
        return False
    finally:
        if mailer is not None:
            mailer.close()


def print_console_report(snap):
    print()
    print(render_text(snap, "console preview (no email)"))


def parse_times(values):
    out = []
    for v in values:
        parts = v.strip().split(":")
        if len(parts) not in (2, 3):
            raise ValueError("Invalid time '%s' (use HH:MM or HH:MM:SS)" % v)
        h, m = int(parts[0]), int(parts[1])
        s = int(parts[2]) if len(parts) == 3 else 0
        if not (0 <= h < 24 and 0 <= m < 60 and 0 <= s < 60):
            raise ValueError("Time out of range: '%s'" % v)
        out.append((h, m, s))
    if not out:
        raise ValueError("At least one time is required")
    return sorted(set(out))


def next_run(after, times):
    cands = []
    for d in (0, 1, 2):
        target_date = after.date() + timedelta(days=d)
        for h, m, s in times:
            naive = datetime.combine(target_date, dt_time(h, m, s))
            cand = naive.replace(tzinfo=TZ) if TZ else naive.astimezone()
            cands.append(cand)
    return min(c for c in cands if c > after)


def wait_until(target, label="Waiting", show=True):
    """Sleep to the target wall-clock time: coarse sleep first, then fine sleep for accuracy."""
    show = show and sys.stdout.isatty()
    last_print = float("-inf")
    while True:
        remaining = (target - now()).total_seconds()
        if remaining <= 0:
            break
        if show and time.monotonic() - last_print >= 1:
            hh, rem = divmod(int(remaining + 0.999), 3600)
            mm, ss = divmod(rem, 60)
            sys.stdout.write("\r  %s %02d:%02d:%02d  (target %s)   " % (label, hh, mm, ss, target.strftime("%a %H:%M:%S")))
            sys.stdout.flush()
            last_print = time.monotonic()
        if remaining > 1.5:
            time.sleep(min(1.0, remaining - 1.0))
        elif remaining > 0.05:
            time.sleep(remaining - 0.03)
        else:
            time.sleep(0.001)
    if show:
        sys.stdout.write("\r" + " " * 78 + "\r")
        sys.stdout.flush()


def run_scheduler():
    try:
        times = parse_times(SCHEDULE_TIMES)
    except ValueError as e:
        print("Schedule error: %s" % e)
        return
    problems = config_problems()
    if problems:
        print("Cannot start scheduler:\n  " + "\n  ".join(problems))
        return
    print()
    hr("=")
    print("  Scheduler running. Press Ctrl+C to stop and return to the menu.")
    print("  Times: %s  (%s)" % (", ".join("%02d:%02d:%02d" % t for t in times), TIMEZONE or "local time"))
    print("  Report is prepared %ds early and released at the exact second." % PREPARE_LEAD_SECONDS)
    hr("=")
    last_target = None
    try:
        while True:
            after = max(now(), last_target) if last_target is not None else now()
            target = next_run(after, times)
            last_target = target
            log("Next report at %s" % target.strftime("%a %Y-%m-%d %H:%M:%S"))
            prep_start = target - timedelta(seconds=PREPARE_LEAD_SECONDS)
            if prep_start > now():
                wait_until(prep_start, "Preparing in")
            ok = run_report(scheduled_dt=target, send=True)
            if not ok:
                log("This run failed. The scheduler continues with the next time slot.")
            time.sleep(0.2)
    except KeyboardInterrupt:
        print("\nScheduler stopped.")


# =============================================================================
# Console interface
# =============================================================================


def show_config():
    print()
    hr("=")
    print("  Configuration")
    hr("=")
    rows = [
        ("Location", "%s (%.6f, %.6f)" % (LOCATION_NAME, LATITUDE, LONGITUDE)),
        ("Schedule", ", ".join(SCHEDULE_TIMES) + "  [%s]" % (TIMEZONE or "local time")),
        ("Prepare lead", "%d seconds" % PREPARE_LEAD_SECONDS),
        ("Gmail sender", GMAIL_ADDRESS),
        ("Receivers", ", ".join(RECEIVERS)),
        ("News (India)", NEWS_INDIA_URL),
        ("News (World)", NEWS_WORLD_URL),
        ("Current time", now().strftime("%Y-%m-%d %H:%M:%S %Z")),
    ]
    for k, v in rows:
        print("  %-14s %s" % (k, v))
    for p in config_problems():
        print("  ! " + p)
    hr("=")


def _prompt(text):
    try:
        return input(text).strip()
    except (EOFError, KeyboardInterrupt):
        print()
        return None


def change_schedule():
    global SCHEDULE_TIMES
    print("\n  Current times: %s" % ", ".join(SCHEDULE_TIMES))
    while True:
        raw = _prompt("  Enter new times separated by commas (HH:MM or HH:MM:SS), or press Enter to keep: ")
        if not raw:
            return
        try:
            t = parse_times([x for x in raw.split(",") if x.strip()])
            SCHEDULE_TIMES = ["%02d:%02d:%02d" % x for x in t]
            print("  Schedule updated for this session: %s" % ", ".join(SCHEDULE_TIMES))
            print("  (Edit SCHEDULE_TIMES in app.py to make it permanent.)")
            return
        except ValueError as e:
            print("  %s. Try again or press Enter to cancel." % e)


def configure_session():
    """Interactively update location, Gmail and receiver for the current session."""
    global LOCATION_NAME, LATITUDE, LONGITUDE, GMAIL_ADDRESS, GMAIL_APP_PASSWORD, RECEIVERS
    print("\n  Session configuration (press Enter to keep the current value):")
    val = _prompt("  Location name [%s]: " % LOCATION_NAME)
    if val is None:
        return
    if val:
        LOCATION_NAME = val
    val = _prompt("  Latitude [%.6f]: " % LATITUDE)
    if val is None:
        return
    if val:
        try:
            lat = float(val)
            if -90 <= lat <= 90:
                LATITUDE = lat
            else:
                print("  Latitude must be between -90 and 90 (kept %.6f)." % LATITUDE)
        except ValueError:
            print("  Invalid number (kept %.6f)." % LATITUDE)
    val = _prompt("  Longitude [%.6f]: " % LONGITUDE)
    if val is None:
        return
    if val:
        try:
            lon = float(val)
            if -180 <= lon <= 180:
                LONGITUDE = lon
            else:
                print("  Longitude must be between -180 and 180 (kept %.6f)." % LONGITUDE)
        except ValueError:
            print("  Invalid number (kept %.6f)." % LONGITUDE)
    val = _prompt("  Gmail address [%s]: " % GMAIL_ADDRESS)
    if val is None:
        return
    if val:
        GMAIL_ADDRESS = val
    cur_pwd = "SET" if (GMAIL_APP_PASSWORD.strip() and "xxxx" not in GMAIL_APP_PASSWORD.lower()) else "NOT SET"
    val = _prompt("  Gmail 16-char App Password [%s]: " % cur_pwd)
    if val is None:
        return
    if val:
        GMAIL_APP_PASSWORD = val
    val = _prompt("  Receiver emails (comma-separated) [%s]: " % ", ".join(RECEIVERS))
    if val is None:
        return
    if val:
        recips = [r.strip() for r in val.split(",") if r.strip()]
        if recips:
            RECEIVERS = recips
    print("  Session settings updated. (Edit app.py to make changes permanent.)")


def menu():
    while True:
        print()
        hr("=")
        print("  %s" % APP_NAME)
        hr("=")
        print("   1  Start scheduler (send reports at scheduled times)")
        print("   2  Send a report now (test run)")
        print("   3  Preview weather and news in console (no email)")
        print("   4  Test Gmail SMTP login")
        print("   5  Change schedule times (this session)")
        print("   6  Show configuration")
        print("   7  Configure location and Gmail (this session)")
        print("   0  Exit")
        try:
            choice = input("\n  Select an option: ").strip().rstrip(".").lower()
        except (EOFError, KeyboardInterrupt):
            print()
            return
        ran = True
        try:
            if choice == "1":
                if config_problems():
                    print("\n  Configuration incomplete. Use option 7 first.")
                else:
                    run_scheduler()
            elif choice == "2":
                run_report(None, send=True)
            elif choice == "3":
                run_report(None, send=False)
            elif choice == "4":
                test_smtp()
            elif choice == "5":
                change_schedule()
            elif choice == "6":
                show_config()
            elif choice == "7":
                configure_session()
            elif choice in ("0", "q", "quit", "exit"):
                print("  Goodbye.")
                return
            else:
                print("  Please enter a number from 0 to 7.")
                ran = False
        except KeyboardInterrupt:
            print("\n  Cancelled.")
        except Exception as e:
            print("  Error: %s" % e)
        if ran and sys.stdin.isatty():
            _prompt("\n  Press Enter to return to the menu...")


def main():
    ap = argparse.ArgumentParser(description=APP_NAME)
    ap.add_argument("--schedule", action="store_true", help="start the scheduler directly")
    ap.add_argument("--now", action="store_true", help="send one report immediately")
    ap.add_argument("--preview", action="store_true", help="print the report in the console only")
    ap.add_argument("--smtp-test", action="store_true", help="test the Gmail login")
    a = ap.parse_args()
    try:
        if a.schedule:
            run_scheduler()
        elif a.now:
            sys.exit(0 if run_report(None, send=True) else 1)
        elif a.preview:
            sys.exit(0 if run_report(None, send=False) else 1)
        elif a.smtp_test:
            sys.exit(0 if test_smtp() else 1)
        else:
            menu()
    except KeyboardInterrupt:
        print("\nStopped.")


if __name__ == "__main__":
    main()