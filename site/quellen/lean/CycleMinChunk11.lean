import Collatz.CycleMinDefs

/-! Satz 151, Block 11: Abstieg für alle Zahlen in `[720896, 786432)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk11_0 : dscChk 720896 4096 = true := by decide +kernel
theorem dk11_1 : dscChk 724992 4096 = true := by decide +kernel
theorem dk11_2 : dscChk 729088 4096 = true := by decide +kernel
theorem dk11_3 : dscChk 733184 4096 = true := by decide +kernel
theorem dk11_4 : dscChk 737280 4096 = true := by decide +kernel
theorem dk11_5 : dscChk 741376 4096 = true := by decide +kernel
theorem dk11_6 : dscChk 745472 4096 = true := by decide +kernel
theorem dk11_7 : dscChk 749568 4096 = true := by decide +kernel
theorem dk11_8 : dscChk 753664 4096 = true := by decide +kernel
theorem dk11_9 : dscChk 757760 4096 = true := by decide +kernel
theorem dk11_10 : dscChk 761856 4096 = true := by decide +kernel
theorem dk11_11 : dscChk 765952 4096 = true := by decide +kernel
theorem dk11_12 : dscChk 770048 4096 = true := by decide +kernel
theorem dk11_13 : dscChk 774144 4096 = true := by decide +kernel
theorem dk11_14 : dscChk 778240 4096 = true := by decide +kernel
theorem dk11_15 : dscChk 782336 4096 = true := by decide +kernel

theorem dkc11_0 : dscChk 720896 4096 = true := dk11_0
theorem dkc11_1 : dscChk 720896 8192 = true :=
  dscChk_append (a := 720896) 4096 4096 dkc11_0 dk11_1
theorem dkc11_2 : dscChk 720896 12288 = true :=
  dscChk_append (a := 720896) 8192 4096 dkc11_1 dk11_2
theorem dkc11_3 : dscChk 720896 16384 = true :=
  dscChk_append (a := 720896) 12288 4096 dkc11_2 dk11_3
theorem dkc11_4 : dscChk 720896 20480 = true :=
  dscChk_append (a := 720896) 16384 4096 dkc11_3 dk11_4
theorem dkc11_5 : dscChk 720896 24576 = true :=
  dscChk_append (a := 720896) 20480 4096 dkc11_4 dk11_5
theorem dkc11_6 : dscChk 720896 28672 = true :=
  dscChk_append (a := 720896) 24576 4096 dkc11_5 dk11_6
theorem dkc11_7 : dscChk 720896 32768 = true :=
  dscChk_append (a := 720896) 28672 4096 dkc11_6 dk11_7
theorem dkc11_8 : dscChk 720896 36864 = true :=
  dscChk_append (a := 720896) 32768 4096 dkc11_7 dk11_8
theorem dkc11_9 : dscChk 720896 40960 = true :=
  dscChk_append (a := 720896) 36864 4096 dkc11_8 dk11_9
theorem dkc11_10 : dscChk 720896 45056 = true :=
  dscChk_append (a := 720896) 40960 4096 dkc11_9 dk11_10
theorem dkc11_11 : dscChk 720896 49152 = true :=
  dscChk_append (a := 720896) 45056 4096 dkc11_10 dk11_11
theorem dkc11_12 : dscChk 720896 53248 = true :=
  dscChk_append (a := 720896) 49152 4096 dkc11_11 dk11_12
theorem dkc11_13 : dscChk 720896 57344 = true :=
  dscChk_append (a := 720896) 53248 4096 dkc11_12 dk11_13
theorem dkc11_14 : dscChk 720896 61440 = true :=
  dscChk_append (a := 720896) 57344 4096 dkc11_13 dk11_14
theorem dkc11_15 : dscChk 720896 65536 = true :=
  dscChk_append (a := 720896) 61440 4096 dkc11_14 dk11_15

/-- Block 11 vollständig. -/
theorem dkBlock11 : dscChk 720896 65536 = true := dkc11_15

end Collatz
