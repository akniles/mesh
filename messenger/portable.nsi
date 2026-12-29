Unicode True
Name "Mesh Direct"
OutFile "${OUT}"
RequestExecutionLevel user
SetCompressor /SOLID lzma
SilentInstall silent
Section
 InitPluginsDir
 SetOutPath "$PLUGINSDIR"
 File "${SRC}/mesh.jar"
 SetOutPath "$PLUGINSDIR\runtime"
 File /r "${SRC}/runtime/*.*"
 SetOutPath "$PLUGINSDIR"
 IfFileExists "$PLUGINSDIR\runtime\bin\javaw.exe" 0 failed
 ExecWait '"$PLUGINSDIR\runtime\bin\javaw.exe" -jar "$PLUGINSDIR\mesh.jar"' $0
 IfErrors failed
 IntCmp $0 0 done
 failed:
 MessageBox MB_OK|MB_ICONSTOP "Mesh Direct: launch failed. Check disk space and Windows version."
 done:
SectionEnd
