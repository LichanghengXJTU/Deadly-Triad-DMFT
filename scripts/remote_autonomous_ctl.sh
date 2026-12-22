#!/usr/bin/env bash
# =============================================================================
# Wrapper CLI for Autonomous Remote GPU Server Pool Status & Result Collection
# Usage:
#   bash scripts/remote_autonomous_ctl.sh status          # Show Completed / In-Progress / Not-Started
#   bash scripts/remote_autonomous_ctl.sh pull            # Resumably pull newly finished configs
#   bash scripts/remote_autonomous_ctl.sh logs            # View live server pool log tail
#   bash scripts/remote_autonomous_ctl.sh ensure-running  # Ensure server daemon is alive
# =============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
exec python3 "${SCRIPT_DIR}/remote_autonomous_ctl.py" "$@"
