Unicode True
Name "Mesh Probe"
OutFile "${OUT}"
RequestExecutionLevel user
SetCompressor /SOLID lzma
SilentInstall silent
Section
 InitPluginsDir
 SetOutPath "$PLUGINSDIR"
 File "${SRC}/probe.jar"
 SetOutPath "$PLUGINSDIR\runtime"
 File /r "${SRC}/runtime/*.*"
 SetOutPath "$PLUGINSDIR"
 IfFileExists "$PLUGINSDIR\runtime\bin\javaw.exe" 0 failed
 ExecWait '"$PLUGINSDIR\runtime\bin\javaw.exe" -jar "$PLUGINSDIR\probe.jar"' $0
 IfErrors failed
 IntCmp $0 0 done
 failed:
 MessageBox MB_OK|MB_ICONSTOP "Mesh Probe: cannot start the bundled Java runtime."
 done:
SectionEnd
