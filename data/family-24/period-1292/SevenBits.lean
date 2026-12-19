import Exchange
import Meet4232
import MeetB001
import MeetB002
import MeetB003
import MeetB004
import Meet4233
import MeetB006
import MeetB007
import MeetB008
import MeetB009
import Meet4234
import MeetB011
import MeetB012
import MeetB013
import MeetB014
import MeetB015
import MeetB016
import Meet4235
import MeetB018
import MeetB019
import MeetB020
import MeetB021
import MeetB022
import MeetB023
import MeetB024
import MeetB025
import MeetB026
import Meet4236
import MeetB028
import MeetB029
import MeetB030
import MeetB031
import MeetB032
import MeetB033
import Meet4237
import MeetB035
import MeetB036
import MeetB037
import MeetB038
import MeetB039
import Meet4238
import MeetB041
import MeetB042
import MeetB043
import MeetB044
import MeetB045
import MeetB046
import MeetB047
import MeetB048
import MeetB049
import MeetB050
import MeetB051
import MeetB052
import MeetB053
import MeetB054
import MeetB055
import MeetB056
import MeetB057
import MeetB058
import MeetB059
import MeetB060
import MeetB061
import MeetB062
import MeetB063
import MeetB064
import MeetB065
import MeetB066
import MeetB067
import MeetB068
import MeetB069
import MeetB070
import MeetB071
import MeetB072
import MeetB073
import MeetB074
import Meet4239
import MeetB076
import MeetB077
import MeetB078
import MeetB079
import Meet4240
import MeetB081
import MeetB082
import MeetB083
import MeetB084
import Meet4241
import MeetB086
import MeetB087
import MeetB088
import MeetB089
import MeetB090
import MeetB091
import MeetB092
import MeetB093
import MeetB094
import MeetB095
import MeetB096
import MeetB097
import MeetB098
import Meet4242
import MeetB100
import MeetB101
import MeetB102
import MeetB103
import MeetB104
import Meet4243
import MeetB106
import MeetB107
import Meet4244
import MeetB109
import MeetB110
import MeetB111
import MeetB112
import MeetB113
import MeetB114
import MeetB115
import MeetB116
import MeetB117
import MeetB118
import Meet4245
import MeetB120
import MeetB121
import MeetB122
import MeetB123
import MeetB124
import MeetB125
import MeetB126
import MeetB127

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace SevenBits
deriving instance DecidableEq for Grid

def stem := Meet4232.witness.turns.take 301
theorem width : stem.length = 301 := by decide +kernel

theorem liftCounts (w v : Word) (T B : Nat) (z : State)
    (h : orbit w T = z) (cell : z.cell = (8,-20)) (heading : z.heading = .south)
    (size : w.turns.length = B+1) (c : ∀ p, FreeTurn.count w p T ≤ B)
    (e : Agrees w v B) : Exchange.At v T (8,-20) .south z.symbols := by
  obtain ⟨a,b,f⟩ := same_history (Balance.covered c) e
  constructor
  · rw [← a,h,cell]
  · rw [← b,h,heading]
  · intro p
    have r := FreeTurn.symbol w p T
    have r' := c p
    rw [h,size,Nat.mod_eq_of_lt (by omega)] at r
    exact (f p).symm.trans r.symm

noncomputable def stop161088 := Carrier.stop 309 MeetB060.schedule gridMeetB060
theorem time161088 : stop161088.clock = 161088 := by decide +kernel
noncomputable def stop161092 := Carrier.stop 310 MeetB063.schedule gridMeetB063
theorem time161092 : stop161092.clock = 161092 := by decide +kernel
noncomputable def stop161200 := Carrier.stop 308 MeetB002.schedule gridMeetB002
theorem time161200 : stop161200.clock = 161200 := by decide +kernel
noncomputable def stop161204 := Carrier.stop 309 Meet4232.schedule gridMeet4232
theorem time161204 : stop161204.clock = 161204 := by decide +kernel
noncomputable def stop161212 := Carrier.stop 312 MeetB061.schedule gridMeetB061
theorem time161212 : stop161212.clock = 161212 := by decide +kernel
noncomputable def stop161220 := Carrier.stop 312 MeetB001.schedule gridMeetB001
theorem time161220 : stop161220.clock = 161220 := by decide +kernel
noncomputable def stop161224 := Carrier.stop 313 MeetB037.schedule gridMeetB037
theorem time161224 : stop161224.clock = 161224 := by decide +kernel
noncomputable def stop161232 := Carrier.stop 313 MeetB013.schedule gridMeetB013
theorem time161232 : stop161232.clock = 161232 := by decide +kernel
noncomputable def stop161292 := Carrier.stop 307 MeetB124.schedule gridMeetB124
theorem time161292 : stop161292.clock = 161292 := by decide +kernel
noncomputable def stop161300 := Carrier.stop 308 MeetB030.schedule gridMeetB030
theorem time161300 : stop161300.clock = 161300 := by decide +kernel
noncomputable def stop161308 := Carrier.stop 313 MeetB062.schedule gridMeetB062
theorem time161308 : stop161308.clock = 161308 := by decide +kernel
noncomputable def stop161312 := Carrier.stop 309 MeetB007.schedule gridMeetB007
theorem time161312 : stop161312.clock = 161312 := by decide +kernel
noncomputable def stop161552 := Carrier.stop 312 MeetB015.schedule gridMeetB015
theorem time161552 : stop161552.clock = 161552 := by decide +kernel
noncomputable def stop163192 := Carrier.stop 311 MeetB006.schedule gridMeetB006
theorem time163192 : stop163192.clock = 163192 := by decide +kernel
noncomputable def stop163380 := Carrier.stop 318 MeetB094.schedule gridMeetB094
theorem time163380 : stop163380.clock = 163380 := by decide +kernel
noncomputable def stop167324 := Carrier.stop 318 MeetB038.schedule gridMeetB038
theorem time167324 : stop167324.clock = 167324 := by decide +kernel
noncomputable def stop167932 := Carrier.stop 319 MeetB014.schedule gridMeetB014
theorem time167932 : stop167932.clock = 167932 := by decide +kernel
noncomputable def stop175196 := Carrier.stop 309 MeetB012.schedule gridMeetB012
theorem time175196 : stop175196.clock = 175196 := by decide +kernel
noncomputable def stop182092 := Carrier.stop 318 MeetB093.schedule gridMeetB093
theorem time182092 : stop182092.clock = 182092 := by decide +kernel

noncomputable def tape : Nat → Tape
  | 161088 => (Carrier.state 36 stop161088).symbols
  | 161092 => (Carrier.state 36 stop161092).symbols
  | 161200 => (Carrier.state 36 stop161200).symbols
  | 161204 => (Carrier.state 36 stop161204).symbols
  | 161212 => (Carrier.state 36 stop161212).symbols
  | 161220 => (Carrier.state 36 stop161220).symbols
  | 161224 => (Carrier.state 36 stop161224).symbols
  | 161232 => (Carrier.state 36 stop161232).symbols
  | 161292 => (Carrier.state 36 stop161292).symbols
  | 161300 => (Carrier.state 36 stop161300).symbols
  | 161308 => (Carrier.state 36 stop161308).symbols
  | 161312 => (Carrier.state 36 stop161312).symbols
  | 161552 => (Carrier.state 36 stop161552).symbols
  | 163192 => (Carrier.state 36 stop163192).symbols
  | 163380 => (Carrier.state 36 stop163380).symbols
  | 167324 => (Carrier.state 36 stop167324).symbols
  | 167932 => (Carrier.state 36 stop167932).symbols
  | 175196 => (Carrier.state 38 stop175196).symbols
  | 182092 => (Carrier.state 38 stop182092).symbols
  | _ => fun _ => 0

theorem atMeet4232 : Exchange.At Meet4232.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4232.valid Meet4232.blank_chain
  have eq : Carrier.stop 309 Meet4232.schedule gridMeet4232 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4232.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4232.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB001 : Exchange.At MeetB001.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB001.valid MeetB001.blank_chain
  have eq : Carrier.stop 312 MeetB001.schedule gridMeetB001 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB001.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB001.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB002 : Exchange.At MeetB002.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB002.valid MeetB002.blank_chain
  have eq : Carrier.stop 308 MeetB002.schedule gridMeetB002 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB002.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB002.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB003 : Exchange.At MeetB003.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB003.valid MeetB003.blank_chain
  have eq : Carrier.stop 308 MeetB003.schedule gridMeetB003 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB003.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB003.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB004 : Exchange.At MeetB004.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB004.valid MeetB004.blank_chain
  have eq : Carrier.stop 312 MeetB004.schedule gridMeetB004 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB004.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB004.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4233 : Exchange.At Meet4233.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4233.valid Meet4233.blank_chain
  have eq : Carrier.stop 309 Meet4233.schedule gridMeet4233 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4233.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4233.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB006 : Exchange.At MeetB006.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB006.valid MeetB006.blank_chain
  have eq : Carrier.stop 311 MeetB006.schedule gridMeetB006 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB006.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB006.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB007 : Exchange.At MeetB007.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB007.valid MeetB007.blank_chain
  have eq : Carrier.stop 309 MeetB007.schedule gridMeetB007 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB007.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB007.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB008 : Exchange.At MeetB008.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB008.valid MeetB008.blank_chain
  have eq : Carrier.stop 308 MeetB008.schedule gridMeetB008 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB008.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB008.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB009 : Exchange.At MeetB009.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB009.valid MeetB009.blank_chain
  have eq : Carrier.stop 308 MeetB009.schedule gridMeetB009 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB009.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB009.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4234 : Exchange.At Meet4234.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4234.valid Meet4234.blank_chain
  have eq : Carrier.stop 309 Meet4234.schedule gridMeet4234 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4234.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4234.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB011 : Exchange.At MeetB011.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB011.valid MeetB011.blank_chain
  have eq : Carrier.stop 312 MeetB011.schedule gridMeetB011 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB011.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB011.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB012 : Exchange.At MeetB012.witness 175196 (8,-20) .south (tape 175196) := by
  have h := Carrier.from_blank MeetB012.valid MeetB012.blank_chain
  have eq : Carrier.stop 309 MeetB012.schedule gridMeetB012 = stop175196 := by decide +kernel
  rw [eq,time175196] at h
  exact liftCounts MeetB012.rule _ 175196 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB012.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB013 : Exchange.At MeetB013.witness 161232 (8,-20) .south (tape 161232) := by
  have h := Carrier.from_blank MeetB013.valid MeetB013.blank_chain
  have eq : Carrier.stop 313 MeetB013.schedule gridMeetB013 = stop161232 := by decide +kernel
  rw [eq,time161232] at h
  exact liftCounts MeetB013.rule _ 161232 312 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB013.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB014 : Exchange.At MeetB014.witness 167932 (8,-20) .south (tape 167932) := by
  have h := Carrier.from_blank MeetB014.valid MeetB014.blank_chain
  have eq : Carrier.stop 319 MeetB014.schedule gridMeetB014 = stop167932 := by decide +kernel
  rw [eq,time167932] at h
  exact liftCounts MeetB014.rule _ 167932 318 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB014.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB015 : Exchange.At MeetB015.witness 161552 (8,-20) .south (tape 161552) := by
  have h := Carrier.from_blank MeetB015.valid MeetB015.blank_chain
  have eq : Carrier.stop 312 MeetB015.schedule gridMeetB015 = stop161552 := by decide +kernel
  rw [eq,time161552] at h
  exact liftCounts MeetB015.rule _ 161552 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB015.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB016 : Exchange.At MeetB016.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB016.valid MeetB016.blank_chain
  have eq : Carrier.stop 312 MeetB016.schedule gridMeetB016 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB016.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB016.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4235 : Exchange.At Meet4235.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4235.valid Meet4235.blank_chain
  have eq : Carrier.stop 309 Meet4235.schedule gridMeet4235 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4235.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4235.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB018 : Exchange.At MeetB018.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB018.valid MeetB018.blank_chain
  have eq : Carrier.stop 311 MeetB018.schedule gridMeetB018 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB018.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB018.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB019 : Exchange.At MeetB019.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB019.valid MeetB019.blank_chain
  have eq : Carrier.stop 309 MeetB019.schedule gridMeetB019 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB019.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB019.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB020 : Exchange.At MeetB020.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank MeetB020.valid MeetB020.blank_chain
  have eq : Carrier.stop 309 MeetB020.schedule gridMeetB020 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts MeetB020.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB020.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB021 : Exchange.At MeetB021.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB021.valid MeetB021.blank_chain
  have eq : Carrier.stop 312 MeetB021.schedule gridMeetB021 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB021.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB021.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB022 : Exchange.At MeetB022.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB022.valid MeetB022.blank_chain
  have eq : Carrier.stop 308 MeetB022.schedule gridMeetB022 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB022.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB022.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB023 : Exchange.At MeetB023.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB023.valid MeetB023.blank_chain
  have eq : Carrier.stop 308 MeetB023.schedule gridMeetB023 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB023.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB023.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB024 : Exchange.At MeetB024.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB024.valid MeetB024.blank_chain
  have eq : Carrier.stop 311 MeetB024.schedule gridMeetB024 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB024.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB024.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB025 : Exchange.At MeetB025.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB025.valid MeetB025.blank_chain
  have eq : Carrier.stop 309 MeetB025.schedule gridMeetB025 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB025.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB025.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB026 : Exchange.At MeetB026.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB026.valid MeetB026.blank_chain
  have eq : Carrier.stop 312 MeetB026.schedule gridMeetB026 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB026.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB026.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4236 : Exchange.At Meet4236.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4236.valid Meet4236.blank_chain
  have eq : Carrier.stop 309 Meet4236.schedule gridMeet4236 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4236.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4236.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB028 : Exchange.At MeetB028.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB028.valid MeetB028.blank_chain
  have eq : Carrier.stop 309 MeetB028.schedule gridMeetB028 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB028.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB028.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB029 : Exchange.At MeetB029.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB029.valid MeetB029.blank_chain
  have eq : Carrier.stop 311 MeetB029.schedule gridMeetB029 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB029.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB029.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB030 : Exchange.At MeetB030.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB030.valid MeetB030.blank_chain
  have eq : Carrier.stop 308 MeetB030.schedule gridMeetB030 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB030.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB030.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB031 : Exchange.At MeetB031.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB031.valid MeetB031.blank_chain
  have eq : Carrier.stop 308 MeetB031.schedule gridMeetB031 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB031.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB031.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB032 : Exchange.At MeetB032.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB032.valid MeetB032.blank_chain
  have eq : Carrier.stop 308 MeetB032.schedule gridMeetB032 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB032.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB032.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB033 : Exchange.At MeetB033.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB033.valid MeetB033.blank_chain
  have eq : Carrier.stop 308 MeetB033.schedule gridMeetB033 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB033.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB033.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4237 : Exchange.At Meet4237.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4237.valid Meet4237.blank_chain
  have eq : Carrier.stop 309 Meet4237.schedule gridMeet4237 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4237.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4237.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB035 : Exchange.At MeetB035.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB035.valid MeetB035.blank_chain
  have eq : Carrier.stop 312 MeetB035.schedule gridMeetB035 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB035.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB035.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB036 : Exchange.At MeetB036.witness 175196 (8,-20) .south (tape 175196) := by
  have h := Carrier.from_blank MeetB036.valid MeetB036.blank_chain
  have eq : Carrier.stop 309 MeetB036.schedule gridMeetB036 = stop175196 := by decide +kernel
  rw [eq,time175196] at h
  exact liftCounts MeetB036.rule _ 175196 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB036.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB037 : Exchange.At MeetB037.witness 161224 (8,-20) .south (tape 161224) := by
  have h := Carrier.from_blank MeetB037.valid MeetB037.blank_chain
  have eq : Carrier.stop 313 MeetB037.schedule gridMeetB037 = stop161224 := by decide +kernel
  rw [eq,time161224] at h
  exact liftCounts MeetB037.rule _ 161224 312 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB037.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB038 : Exchange.At MeetB038.witness 167324 (8,-20) .south (tape 167324) := by
  have h := Carrier.from_blank MeetB038.valid MeetB038.blank_chain
  have eq : Carrier.stop 318 MeetB038.schedule gridMeetB038 = stop167324 := by decide +kernel
  rw [eq,time167324] at h
  exact liftCounts MeetB038.rule _ 167324 317 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB038.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB039 : Exchange.At MeetB039.witness 161552 (8,-20) .south (tape 161552) := by
  have h := Carrier.from_blank MeetB039.valid MeetB039.blank_chain
  have eq : Carrier.stop 312 MeetB039.schedule gridMeetB039 = stop161552 := by decide +kernel
  rw [eq,time161552] at h
  exact liftCounts MeetB039.rule _ 161552 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB039.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4238 : Exchange.At Meet4238.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4238.valid Meet4238.blank_chain
  have eq : Carrier.stop 309 Meet4238.schedule gridMeet4238 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4238.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4238.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB041 : Exchange.At MeetB041.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB041.valid MeetB041.blank_chain
  have eq : Carrier.stop 312 MeetB041.schedule gridMeetB041 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB041.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB041.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB042 : Exchange.At MeetB042.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB042.valid MeetB042.blank_chain
  have eq : Carrier.stop 308 MeetB042.schedule gridMeetB042 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB042.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB042.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB043 : Exchange.At MeetB043.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB043.valid MeetB043.blank_chain
  have eq : Carrier.stop 308 MeetB043.schedule gridMeetB043 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB043.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB043.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB044 : Exchange.At MeetB044.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB044.valid MeetB044.blank_chain
  have eq : Carrier.stop 312 MeetB044.schedule gridMeetB044 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB044.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB044.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB045 : Exchange.At MeetB045.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank MeetB045.valid MeetB045.blank_chain
  have eq : Carrier.stop 309 MeetB045.schedule gridMeetB045 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts MeetB045.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB045.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB046 : Exchange.At MeetB046.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB046.valid MeetB046.blank_chain
  have eq : Carrier.stop 311 MeetB046.schedule gridMeetB046 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB046.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB046.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB047 : Exchange.At MeetB047.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB047.valid MeetB047.blank_chain
  have eq : Carrier.stop 309 MeetB047.schedule gridMeetB047 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB047.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB047.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB048 : Exchange.At MeetB048.witness 175196 (8,-20) .south (tape 175196) := by
  have h := Carrier.from_blank MeetB048.valid MeetB048.blank_chain
  have eq : Carrier.stop 309 MeetB048.schedule gridMeetB048 = stop175196 := by decide +kernel
  rw [eq,time175196] at h
  exact liftCounts MeetB048.rule _ 175196 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB048.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB049 : Exchange.At MeetB049.witness 161224 (8,-20) .south (tape 161224) := by
  have h := Carrier.from_blank MeetB049.valid MeetB049.blank_chain
  have eq : Carrier.stop 313 MeetB049.schedule gridMeetB049 = stop161224 := by decide +kernel
  rw [eq,time161224] at h
  exact liftCounts MeetB049.rule _ 161224 312 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB049.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB050 : Exchange.At MeetB050.witness 167324 (8,-20) .south (tape 167324) := by
  have h := Carrier.from_blank MeetB050.valid MeetB050.blank_chain
  have eq : Carrier.stop 318 MeetB050.schedule gridMeetB050 = stop167324 := by decide +kernel
  rw [eq,time167324] at h
  exact liftCounts MeetB050.rule _ 167324 317 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB050.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB051 : Exchange.At MeetB051.witness 161552 (8,-20) .south (tape 161552) := by
  have h := Carrier.from_blank MeetB051.valid MeetB051.blank_chain
  have eq : Carrier.stop 312 MeetB051.schedule gridMeetB051 = stop161552 := by decide +kernel
  rw [eq,time161552] at h
  exact liftCounts MeetB051.rule _ 161552 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB051.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB052 : Exchange.At MeetB052.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB052.valid MeetB052.blank_chain
  have eq : Carrier.stop 308 MeetB052.schedule gridMeetB052 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB052.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB052.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB053 : Exchange.At MeetB053.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB053.valid MeetB053.blank_chain
  have eq : Carrier.stop 308 MeetB053.schedule gridMeetB053 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB053.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB053.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB054 : Exchange.At MeetB054.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank MeetB054.valid MeetB054.blank_chain
  have eq : Carrier.stop 309 MeetB054.schedule gridMeetB054 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts MeetB054.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB054.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB055 : Exchange.At MeetB055.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB055.valid MeetB055.blank_chain
  have eq : Carrier.stop 312 MeetB055.schedule gridMeetB055 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB055.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB055.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB056 : Exchange.At MeetB056.witness 167324 (8,-20) .south (tape 167324) := by
  have h := Carrier.from_blank MeetB056.valid MeetB056.blank_chain
  have eq : Carrier.stop 318 MeetB056.schedule gridMeetB056 = stop167324 := by decide +kernel
  rw [eq,time167324] at h
  exact liftCounts MeetB056.rule _ 167324 317 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB056.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB057 : Exchange.At MeetB057.witness 161552 (8,-20) .south (tape 161552) := by
  have h := Carrier.from_blank MeetB057.valid MeetB057.blank_chain
  have eq : Carrier.stop 312 MeetB057.schedule gridMeetB057 = stop161552 := by decide +kernel
  rw [eq,time161552] at h
  exact liftCounts MeetB057.rule _ 161552 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB057.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB058 : Exchange.At MeetB058.witness 175196 (8,-20) .south (tape 175196) := by
  have h := Carrier.from_blank MeetB058.valid MeetB058.blank_chain
  have eq : Carrier.stop 309 MeetB058.schedule gridMeetB058 = stop175196 := by decide +kernel
  rw [eq,time175196] at h
  exact liftCounts MeetB058.rule _ 175196 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB058.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB059 : Exchange.At MeetB059.witness 161224 (8,-20) .south (tape 161224) := by
  have h := Carrier.from_blank MeetB059.valid MeetB059.blank_chain
  have eq : Carrier.stop 313 MeetB059.schedule gridMeetB059 = stop161224 := by decide +kernel
  rw [eq,time161224] at h
  exact liftCounts MeetB059.rule _ 161224 312 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB059.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB060 : Exchange.At MeetB060.witness 161088 (8,-20) .south (tape 161088) := by
  have h := Carrier.from_blank MeetB060.valid MeetB060.blank_chain
  have eq : Carrier.stop 309 MeetB060.schedule gridMeetB060 = stop161088 := by decide +kernel
  rw [eq,time161088] at h
  exact liftCounts MeetB060.rule _ 161088 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB060.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB061 : Exchange.At MeetB061.witness 161212 (8,-20) .south (tape 161212) := by
  have h := Carrier.from_blank MeetB061.valid MeetB061.blank_chain
  have eq : Carrier.stop 312 MeetB061.schedule gridMeetB061 = stop161212 := by decide +kernel
  rw [eq,time161212] at h
  exact liftCounts MeetB061.rule _ 161212 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB061.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB062 : Exchange.At MeetB062.witness 161308 (8,-20) .south (tape 161308) := by
  have h := Carrier.from_blank MeetB062.valid MeetB062.blank_chain
  have eq : Carrier.stop 313 MeetB062.schedule gridMeetB062 = stop161308 := by decide +kernel
  rw [eq,time161308] at h
  exact liftCounts MeetB062.rule _ 161308 312 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB062.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB063 : Exchange.At MeetB063.witness 161092 (8,-20) .south (tape 161092) := by
  have h := Carrier.from_blank MeetB063.valid MeetB063.blank_chain
  have eq : Carrier.stop 310 MeetB063.schedule gridMeetB063 = stop161092 := by decide +kernel
  rw [eq,time161092] at h
  exact liftCounts MeetB063.rule _ 161092 309 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB063.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB064 : Exchange.At MeetB064.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB064.valid MeetB064.blank_chain
  have eq : Carrier.stop 312 MeetB064.schedule gridMeetB064 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB064.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB064.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB065 : Exchange.At MeetB065.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank MeetB065.valid MeetB065.blank_chain
  have eq : Carrier.stop 309 MeetB065.schedule gridMeetB065 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts MeetB065.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB065.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB066 : Exchange.At MeetB066.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB066.valid MeetB066.blank_chain
  have eq : Carrier.stop 311 MeetB066.schedule gridMeetB066 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB066.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB066.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB067 : Exchange.At MeetB067.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB067.valid MeetB067.blank_chain
  have eq : Carrier.stop 309 MeetB067.schedule gridMeetB067 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB067.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB067.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB068 : Exchange.At MeetB068.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank MeetB068.valid MeetB068.blank_chain
  have eq : Carrier.stop 309 MeetB068.schedule gridMeetB068 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts MeetB068.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB068.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB069 : Exchange.At MeetB069.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB069.valid MeetB069.blank_chain
  have eq : Carrier.stop 312 MeetB069.schedule gridMeetB069 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB069.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB069.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB070 : Exchange.At MeetB070.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB070.valid MeetB070.blank_chain
  have eq : Carrier.stop 308 MeetB070.schedule gridMeetB070 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB070.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB070.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB071 : Exchange.At MeetB071.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB071.valid MeetB071.blank_chain
  have eq : Carrier.stop 308 MeetB071.schedule gridMeetB071 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB071.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB071.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB072 : Exchange.At MeetB072.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB072.valid MeetB072.blank_chain
  have eq : Carrier.stop 311 MeetB072.schedule gridMeetB072 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB072.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB072.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB073 : Exchange.At MeetB073.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB073.valid MeetB073.blank_chain
  have eq : Carrier.stop 309 MeetB073.schedule gridMeetB073 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB073.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB073.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB074 : Exchange.At MeetB074.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB074.valid MeetB074.blank_chain
  have eq : Carrier.stop 312 MeetB074.schedule gridMeetB074 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB074.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB074.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4239 : Exchange.At Meet4239.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4239.valid Meet4239.blank_chain
  have eq : Carrier.stop 309 Meet4239.schedule gridMeet4239 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4239.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4239.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB076 : Exchange.At MeetB076.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB076.valid MeetB076.blank_chain
  have eq : Carrier.stop 309 MeetB076.schedule gridMeetB076 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB076.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB076.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB077 : Exchange.At MeetB077.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB077.valid MeetB077.blank_chain
  have eq : Carrier.stop 311 MeetB077.schedule gridMeetB077 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB077.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB077.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB078 : Exchange.At MeetB078.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB078.valid MeetB078.blank_chain
  have eq : Carrier.stop 308 MeetB078.schedule gridMeetB078 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB078.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB078.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB079 : Exchange.At MeetB079.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB079.valid MeetB079.blank_chain
  have eq : Carrier.stop 308 MeetB079.schedule gridMeetB079 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB079.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB079.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4240 : Exchange.At Meet4240.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4240.valid Meet4240.blank_chain
  have eq : Carrier.stop 309 Meet4240.schedule gridMeet4240 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4240.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4240.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB081 : Exchange.At MeetB081.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB081.valid MeetB081.blank_chain
  have eq : Carrier.stop 312 MeetB081.schedule gridMeetB081 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB081.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB081.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB082 : Exchange.At MeetB082.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB082.valid MeetB082.blank_chain
  have eq : Carrier.stop 308 MeetB082.schedule gridMeetB082 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB082.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB082.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB083 : Exchange.At MeetB083.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB083.valid MeetB083.blank_chain
  have eq : Carrier.stop 308 MeetB083.schedule gridMeetB083 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB083.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB083.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB084 : Exchange.At MeetB084.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB084.valid MeetB084.blank_chain
  have eq : Carrier.stop 312 MeetB084.schedule gridMeetB084 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB084.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB084.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4241 : Exchange.At Meet4241.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4241.valid Meet4241.blank_chain
  have eq : Carrier.stop 309 Meet4241.schedule gridMeet4241 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4241.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4241.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB086 : Exchange.At MeetB086.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB086.valid MeetB086.blank_chain
  have eq : Carrier.stop 311 MeetB086.schedule gridMeetB086 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB086.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB086.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB087 : Exchange.At MeetB087.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB087.valid MeetB087.blank_chain
  have eq : Carrier.stop 309 MeetB087.schedule gridMeetB087 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB087.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB087.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB088 : Exchange.At MeetB088.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB088.valid MeetB088.blank_chain
  have eq : Carrier.stop 308 MeetB088.schedule gridMeetB088 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB088.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB088.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB089 : Exchange.At MeetB089.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB089.valid MeetB089.blank_chain
  have eq : Carrier.stop 308 MeetB089.schedule gridMeetB089 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB089.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB089.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB090 : Exchange.At MeetB090.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank MeetB090.valid MeetB090.blank_chain
  have eq : Carrier.stop 309 MeetB090.schedule gridMeetB090 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts MeetB090.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB090.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB091 : Exchange.At MeetB091.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB091.valid MeetB091.blank_chain
  have eq : Carrier.stop 312 MeetB091.schedule gridMeetB091 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB091.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB091.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB092 : Exchange.At MeetB092.witness 175196 (8,-20) .south (tape 175196) := by
  have h := Carrier.from_blank MeetB092.valid MeetB092.blank_chain
  have eq : Carrier.stop 309 MeetB092.schedule gridMeetB092 = stop175196 := by decide +kernel
  rw [eq,time175196] at h
  exact liftCounts MeetB092.rule _ 175196 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB092.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB093 : Exchange.At MeetB093.witness 182092 (8,-20) .south (tape 182092) := by
  have h := Carrier.from_blank MeetB093.valid MeetB093.blank_chain
  have eq : Carrier.stop 318 MeetB093.schedule gridMeetB093 = stop182092 := by decide +kernel
  rw [eq,time182092] at h
  exact liftCounts MeetB093.rule _ 182092 317 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB093.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB094 : Exchange.At MeetB094.witness 163380 (8,-20) .south (tape 163380) := by
  have h := Carrier.from_blank MeetB094.valid MeetB094.blank_chain
  have eq : Carrier.stop 318 MeetB094.schedule gridMeetB094 = stop163380 := by decide +kernel
  rw [eq,time163380] at h
  exact liftCounts MeetB094.rule _ 163380 317 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB094.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB095 : Exchange.At MeetB095.witness 161552 (8,-20) .south (tape 161552) := by
  have h := Carrier.from_blank MeetB095.valid MeetB095.blank_chain
  have eq : Carrier.stop 312 MeetB095.schedule gridMeetB095 = stop161552 := by decide +kernel
  rw [eq,time161552] at h
  exact liftCounts MeetB095.rule _ 161552 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB095.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB096 : Exchange.At MeetB096.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB096.valid MeetB096.blank_chain
  have eq : Carrier.stop 311 MeetB096.schedule gridMeetB096 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB096.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB096.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB097 : Exchange.At MeetB097.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB097.valid MeetB097.blank_chain
  have eq : Carrier.stop 309 MeetB097.schedule gridMeetB097 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB097.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB097.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB098 : Exchange.At MeetB098.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB098.valid MeetB098.blank_chain
  have eq : Carrier.stop 312 MeetB098.schedule gridMeetB098 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB098.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB098.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4242 : Exchange.At Meet4242.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4242.valid Meet4242.blank_chain
  have eq : Carrier.stop 309 Meet4242.schedule gridMeet4242 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4242.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4242.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB100 : Exchange.At MeetB100.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB100.valid MeetB100.blank_chain
  have eq : Carrier.stop 309 MeetB100.schedule gridMeetB100 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB100.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB100.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB101 : Exchange.At MeetB101.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB101.valid MeetB101.blank_chain
  have eq : Carrier.stop 311 MeetB101.schedule gridMeetB101 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB101.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB101.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB102 : Exchange.At MeetB102.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB102.valid MeetB102.blank_chain
  have eq : Carrier.stop 308 MeetB102.schedule gridMeetB102 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB102.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB102.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB103 : Exchange.At MeetB103.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB103.valid MeetB103.blank_chain
  have eq : Carrier.stop 308 MeetB103.schedule gridMeetB103 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB103.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB103.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB104 : Exchange.At MeetB104.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB104.valid MeetB104.blank_chain
  have eq : Carrier.stop 312 MeetB104.schedule gridMeetB104 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB104.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB104.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4243 : Exchange.At Meet4243.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4243.valid Meet4243.blank_chain
  have eq : Carrier.stop 309 Meet4243.schedule gridMeet4243 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4243.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4243.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB106 : Exchange.At MeetB106.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB106.valid MeetB106.blank_chain
  have eq : Carrier.stop 311 MeetB106.schedule gridMeetB106 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB106.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB106.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB107 : Exchange.At MeetB107.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB107.valid MeetB107.blank_chain
  have eq : Carrier.stop 309 MeetB107.schedule gridMeetB107 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB107.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB107.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4244 : Exchange.At Meet4244.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4244.valid Meet4244.blank_chain
  have eq : Carrier.stop 309 Meet4244.schedule gridMeet4244 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4244.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4244.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB109 : Exchange.At MeetB109.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB109.valid MeetB109.blank_chain
  have eq : Carrier.stop 312 MeetB109.schedule gridMeetB109 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB109.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB109.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB110 : Exchange.At MeetB110.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB110.valid MeetB110.blank_chain
  have eq : Carrier.stop 308 MeetB110.schedule gridMeetB110 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB110.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB110.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB111 : Exchange.At MeetB111.witness 161200 (8,-20) .south (tape 161200) := by
  have h := Carrier.from_blank MeetB111.valid MeetB111.blank_chain
  have eq : Carrier.stop 308 MeetB111.schedule gridMeetB111 = stop161200 := by decide +kernel
  rw [eq,time161200] at h
  exact liftCounts MeetB111.rule _ 161200 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB111.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB112 : Exchange.At MeetB112.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB112.valid MeetB112.blank_chain
  have eq : Carrier.stop 309 MeetB112.schedule gridMeetB112 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB112.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB112.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB113 : Exchange.At MeetB113.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB113.valid MeetB113.blank_chain
  have eq : Carrier.stop 311 MeetB113.schedule gridMeetB113 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB113.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB113.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB114 : Exchange.At MeetB114.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB114.valid MeetB114.blank_chain
  have eq : Carrier.stop 308 MeetB114.schedule gridMeetB114 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB114.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB114.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB115 : Exchange.At MeetB115.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB115.valid MeetB115.blank_chain
  have eq : Carrier.stop 308 MeetB115.schedule gridMeetB115 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB115.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB115.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB116 : Exchange.At MeetB116.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB116.valid MeetB116.blank_chain
  have eq : Carrier.stop 311 MeetB116.schedule gridMeetB116 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB116.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB116.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB117 : Exchange.At MeetB117.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB117.valid MeetB117.blank_chain
  have eq : Carrier.stop 309 MeetB117.schedule gridMeetB117 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB117.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB117.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB118 : Exchange.At MeetB118.witness 161220 (8,-20) .south (tape 161220) := by
  have h := Carrier.from_blank MeetB118.valid MeetB118.blank_chain
  have eq : Carrier.stop 312 MeetB118.schedule gridMeetB118 = stop161220 := by decide +kernel
  rw [eq,time161220] at h
  exact liftCounts MeetB118.rule _ 161220 311 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB118.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeet4245 : Exchange.At Meet4245.witness 161204 (8,-20) .south (tape 161204) := by
  have h := Carrier.from_blank Meet4245.valid Meet4245.blank_chain
  have eq : Carrier.stop 309 Meet4245.schedule gridMeet4245 = stop161204 := by decide +kernel
  rw [eq,time161204] at h
  exact liftCounts Meet4245.rule _ 161204 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) Meet4245.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB120 : Exchange.At MeetB120.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB120.valid MeetB120.blank_chain
  have eq : Carrier.stop 308 MeetB120.schedule gridMeetB120 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB120.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB120.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB121 : Exchange.At MeetB121.witness 161300 (8,-20) .south (tape 161300) := by
  have h := Carrier.from_blank MeetB121.valid MeetB121.blank_chain
  have eq : Carrier.stop 308 MeetB121.schedule gridMeetB121 = stop161300 := by decide +kernel
  rw [eq,time161300] at h
  exact liftCounts MeetB121.rule _ 161300 307 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB121.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB122 : Exchange.At MeetB122.witness 161312 (8,-20) .south (tape 161312) := by
  have h := Carrier.from_blank MeetB122.valid MeetB122.blank_chain
  have eq : Carrier.stop 309 MeetB122.schedule gridMeetB122 = stop161312 := by decide +kernel
  rw [eq,time161312] at h
  exact liftCounts MeetB122.rule _ 161312 308 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB122.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB123 : Exchange.At MeetB123.witness 163192 (8,-20) .south (tape 163192) := by
  have h := Carrier.from_blank MeetB123.valid MeetB123.blank_chain
  have eq : Carrier.stop 311 MeetB123.schedule gridMeetB123 = stop163192 := by decide +kernel
  rw [eq,time163192] at h
  exact liftCounts MeetB123.rule _ 163192 310 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB123.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB124 : Exchange.At MeetB124.witness 161292 (8,-20) .south (tape 161292) := by
  have h := Carrier.from_blank MeetB124.valid MeetB124.blank_chain
  have eq : Carrier.stop 307 MeetB124.schedule gridMeetB124 = stop161292 := by decide +kernel
  rw [eq,time161292] at h
  exact liftCounts MeetB124.rule _ 161292 306 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB124.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB125 : Exchange.At MeetB125.witness 161292 (8,-20) .south (tape 161292) := by
  have h := Carrier.from_blank MeetB125.valid MeetB125.blank_chain
  have eq : Carrier.stop 307 MeetB125.schedule gridMeetB125 = stop161292 := by decide +kernel
  rw [eq,time161292] at h
  exact liftCounts MeetB125.rule _ 161292 306 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB125.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB126 : Exchange.At MeetB126.witness 161292 (8,-20) .south (tape 161292) := by
  have h := Carrier.from_blank MeetB126.valid MeetB126.blank_chain
  have eq : Carrier.stop 307 MeetB126.schedule gridMeetB126 = stop161292 := by decide +kernel
  rw [eq,time161292] at h
  exact liftCounts MeetB126.rule _ 161292 306 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB126.bounded (CheckPrefix.sound (by decide +kernel))

theorem atMeetB127 : Exchange.At MeetB127.witness 161292 (8,-20) .south (tape 161292) := by
  have h := Carrier.from_blank MeetB127.valid MeetB127.blank_chain
  have eq : Carrier.stop 307 MeetB127.schedule gridMeetB127 = stop161292 := by decide +kernel
  rw [eq,time161292] at h
  exact liftCounts MeetB127.rule _ 161292 306 _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) MeetB127.bounded (CheckPrefix.sound (by decide +kernel))

def Works (xs : List Rotor) : Prop :=
  ∃ (w : Word) (T : Nat), w.turns = stem ++ xs ∧ Primitive w ∧ T ≤ 182092 ∧
    Exchange.At w T (8,-20) .south (tape T) ∧
    RawEntry w Meet4232.split T Meet4232.frame ∧
    Highway (fun i => orbit w (T+i)) 1212 (2,-2)
theorem every (a b c d e f g : Rotor) : Works [a,b,c,d,e,f,g] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g
  · exact ⟨Meet4232.witness,161204,by decide +kernel,Meet4232.primitive,by decide,
       atMeet4232,Meet4232.transferred.1,Meet4232.least⟩
  · exact ⟨MeetB001.witness,161220,by decide +kernel,MeetB001.primitive,by decide,
       atMeetB001,MeetB001.transferred.1,MeetB001.least⟩
  · exact ⟨MeetB002.witness,161200,by decide +kernel,MeetB002.primitive,by decide,
       atMeetB002,MeetB002.transferred.1,MeetB002.least⟩
  · exact ⟨MeetB003.witness,161200,by decide +kernel,MeetB003.primitive,by decide,
       atMeetB003,MeetB003.transferred.1,MeetB003.least⟩
  · exact ⟨MeetB004.witness,161220,by decide +kernel,MeetB004.primitive,by decide,
       atMeetB004,MeetB004.transferred.1,MeetB004.least⟩
  · exact ⟨Meet4233.witness,161204,by decide +kernel,Meet4233.primitive,by decide,
       atMeet4233,Meet4233.transferred.1,Meet4233.least⟩
  · exact ⟨MeetB006.witness,163192,by decide +kernel,MeetB006.primitive,by decide,
       atMeetB006,MeetB006.transferred.1,MeetB006.least⟩
  · exact ⟨MeetB007.witness,161312,by decide +kernel,MeetB007.primitive,by decide,
       atMeetB007,MeetB007.transferred.1,MeetB007.least⟩
  · exact ⟨MeetB008.witness,161200,by decide +kernel,MeetB008.primitive,by decide,
       atMeetB008,MeetB008.transferred.1,MeetB008.least⟩
  · exact ⟨MeetB009.witness,161200,by decide +kernel,MeetB009.primitive,by decide,
       atMeetB009,MeetB009.transferred.1,MeetB009.least⟩
  · exact ⟨Meet4234.witness,161204,by decide +kernel,Meet4234.primitive,by decide,
       atMeet4234,Meet4234.transferred.1,Meet4234.least⟩
  · exact ⟨MeetB011.witness,161220,by decide +kernel,MeetB011.primitive,by decide,
       atMeetB011,MeetB011.transferred.1,MeetB011.least⟩
  · exact ⟨MeetB012.witness,175196,by decide +kernel,MeetB012.primitive,by decide,
       atMeetB012,MeetB012.transferred.1,MeetB012.least⟩
  · exact ⟨MeetB013.witness,161232,by decide +kernel,MeetB013.primitive,by decide,
       atMeetB013,MeetB013.transferred.1,MeetB013.least⟩
  · exact ⟨MeetB014.witness,167932,by decide +kernel,MeetB014.primitive,by decide,
       atMeetB014,MeetB014.transferred.1,MeetB014.least⟩
  · exact ⟨MeetB015.witness,161552,by decide +kernel,MeetB015.primitive,by decide,
       atMeetB015,MeetB015.transferred.1,MeetB015.least⟩
  · exact ⟨MeetB016.witness,161220,by decide +kernel,MeetB016.primitive,by decide,
       atMeetB016,MeetB016.transferred.1,MeetB016.least⟩
  · exact ⟨Meet4235.witness,161204,by decide +kernel,Meet4235.primitive,by decide,
       atMeet4235,Meet4235.transferred.1,Meet4235.least⟩
  · exact ⟨MeetB018.witness,163192,by decide +kernel,MeetB018.primitive,by decide,
       atMeetB018,MeetB018.transferred.1,MeetB018.least⟩
  · exact ⟨MeetB019.witness,161312,by decide +kernel,MeetB019.primitive,by decide,
       atMeetB019,MeetB019.transferred.1,MeetB019.least⟩
  · exact ⟨MeetB020.witness,161204,by decide +kernel,MeetB020.primitive,by decide,
       atMeetB020,MeetB020.transferred.1,MeetB020.least⟩
  · exact ⟨MeetB021.witness,161220,by decide +kernel,MeetB021.primitive,by decide,
       atMeetB021,MeetB021.transferred.1,MeetB021.least⟩
  · exact ⟨MeetB022.witness,161200,by decide +kernel,MeetB022.primitive,by decide,
       atMeetB022,MeetB022.transferred.1,MeetB022.least⟩
  · exact ⟨MeetB023.witness,161200,by decide +kernel,MeetB023.primitive,by decide,
       atMeetB023,MeetB023.transferred.1,MeetB023.least⟩
  · exact ⟨MeetB024.witness,163192,by decide +kernel,MeetB024.primitive,by decide,
       atMeetB024,MeetB024.transferred.1,MeetB024.least⟩
  · exact ⟨MeetB025.witness,161312,by decide +kernel,MeetB025.primitive,by decide,
       atMeetB025,MeetB025.transferred.1,MeetB025.least⟩
  · exact ⟨MeetB026.witness,161220,by decide +kernel,MeetB026.primitive,by decide,
       atMeetB026,MeetB026.transferred.1,MeetB026.least⟩
  · exact ⟨Meet4236.witness,161204,by decide +kernel,Meet4236.primitive,by decide,
       atMeet4236,Meet4236.transferred.1,Meet4236.least⟩
  · exact ⟨MeetB028.witness,161312,by decide +kernel,MeetB028.primitive,by decide,
       atMeetB028,MeetB028.transferred.1,MeetB028.least⟩
  · exact ⟨MeetB029.witness,163192,by decide +kernel,MeetB029.primitive,by decide,
       atMeetB029,MeetB029.transferred.1,MeetB029.least⟩
  · exact ⟨MeetB030.witness,161300,by decide +kernel,MeetB030.primitive,by decide,
       atMeetB030,MeetB030.transferred.1,MeetB030.least⟩
  · exact ⟨MeetB031.witness,161300,by decide +kernel,MeetB031.primitive,by decide,
       atMeetB031,MeetB031.transferred.1,MeetB031.least⟩
  · exact ⟨MeetB032.witness,161200,by decide +kernel,MeetB032.primitive,by decide,
       atMeetB032,MeetB032.transferred.1,MeetB032.least⟩
  · exact ⟨MeetB033.witness,161200,by decide +kernel,MeetB033.primitive,by decide,
       atMeetB033,MeetB033.transferred.1,MeetB033.least⟩
  · exact ⟨Meet4237.witness,161204,by decide +kernel,Meet4237.primitive,by decide,
       atMeet4237,Meet4237.transferred.1,Meet4237.least⟩
  · exact ⟨MeetB035.witness,161220,by decide +kernel,MeetB035.primitive,by decide,
       atMeetB035,MeetB035.transferred.1,MeetB035.least⟩
  · exact ⟨MeetB036.witness,175196,by decide +kernel,MeetB036.primitive,by decide,
       atMeetB036,MeetB036.transferred.1,MeetB036.least⟩
  · exact ⟨MeetB037.witness,161224,by decide +kernel,MeetB037.primitive,by decide,
       atMeetB037,MeetB037.transferred.1,MeetB037.least⟩
  · exact ⟨MeetB038.witness,167324,by decide +kernel,MeetB038.primitive,by decide,
       atMeetB038,MeetB038.transferred.1,MeetB038.least⟩
  · exact ⟨MeetB039.witness,161552,by decide +kernel,MeetB039.primitive,by decide,
       atMeetB039,MeetB039.transferred.1,MeetB039.least⟩
  · exact ⟨Meet4238.witness,161204,by decide +kernel,Meet4238.primitive,by decide,
       atMeet4238,Meet4238.transferred.1,Meet4238.least⟩
  · exact ⟨MeetB041.witness,161220,by decide +kernel,MeetB041.primitive,by decide,
       atMeetB041,MeetB041.transferred.1,MeetB041.least⟩
  · exact ⟨MeetB042.witness,161200,by decide +kernel,MeetB042.primitive,by decide,
       atMeetB042,MeetB042.transferred.1,MeetB042.least⟩
  · exact ⟨MeetB043.witness,161200,by decide +kernel,MeetB043.primitive,by decide,
       atMeetB043,MeetB043.transferred.1,MeetB043.least⟩
  · exact ⟨MeetB044.witness,161220,by decide +kernel,MeetB044.primitive,by decide,
       atMeetB044,MeetB044.transferred.1,MeetB044.least⟩
  · exact ⟨MeetB045.witness,161204,by decide +kernel,MeetB045.primitive,by decide,
       atMeetB045,MeetB045.transferred.1,MeetB045.least⟩
  · exact ⟨MeetB046.witness,163192,by decide +kernel,MeetB046.primitive,by decide,
       atMeetB046,MeetB046.transferred.1,MeetB046.least⟩
  · exact ⟨MeetB047.witness,161312,by decide +kernel,MeetB047.primitive,by decide,
       atMeetB047,MeetB047.transferred.1,MeetB047.least⟩
  · exact ⟨MeetB048.witness,175196,by decide +kernel,MeetB048.primitive,by decide,
       atMeetB048,MeetB048.transferred.1,MeetB048.least⟩
  · exact ⟨MeetB049.witness,161224,by decide +kernel,MeetB049.primitive,by decide,
       atMeetB049,MeetB049.transferred.1,MeetB049.least⟩
  · exact ⟨MeetB050.witness,167324,by decide +kernel,MeetB050.primitive,by decide,
       atMeetB050,MeetB050.transferred.1,MeetB050.least⟩
  · exact ⟨MeetB051.witness,161552,by decide +kernel,MeetB051.primitive,by decide,
       atMeetB051,MeetB051.transferred.1,MeetB051.least⟩
  · exact ⟨MeetB052.witness,161200,by decide +kernel,MeetB052.primitive,by decide,
       atMeetB052,MeetB052.transferred.1,MeetB052.least⟩
  · exact ⟨MeetB053.witness,161200,by decide +kernel,MeetB053.primitive,by decide,
       atMeetB053,MeetB053.transferred.1,MeetB053.least⟩
  · exact ⟨MeetB054.witness,161204,by decide +kernel,MeetB054.primitive,by decide,
       atMeetB054,MeetB054.transferred.1,MeetB054.least⟩
  · exact ⟨MeetB055.witness,161220,by decide +kernel,MeetB055.primitive,by decide,
       atMeetB055,MeetB055.transferred.1,MeetB055.least⟩
  · exact ⟨MeetB056.witness,167324,by decide +kernel,MeetB056.primitive,by decide,
       atMeetB056,MeetB056.transferred.1,MeetB056.least⟩
  · exact ⟨MeetB057.witness,161552,by decide +kernel,MeetB057.primitive,by decide,
       atMeetB057,MeetB057.transferred.1,MeetB057.least⟩
  · exact ⟨MeetB058.witness,175196,by decide +kernel,MeetB058.primitive,by decide,
       atMeetB058,MeetB058.transferred.1,MeetB058.least⟩
  · exact ⟨MeetB059.witness,161224,by decide +kernel,MeetB059.primitive,by decide,
       atMeetB059,MeetB059.transferred.1,MeetB059.least⟩
  · exact ⟨MeetB060.witness,161088,by decide +kernel,MeetB060.primitive,by decide,
       atMeetB060,MeetB060.transferred.1,MeetB060.least⟩
  · exact ⟨MeetB061.witness,161212,by decide +kernel,MeetB061.primitive,by decide,
       atMeetB061,MeetB061.transferred.1,MeetB061.least⟩
  · exact ⟨MeetB062.witness,161308,by decide +kernel,MeetB062.primitive,by decide,
       atMeetB062,MeetB062.transferred.1,MeetB062.least⟩
  · exact ⟨MeetB063.witness,161092,by decide +kernel,MeetB063.primitive,by decide,
       atMeetB063,MeetB063.transferred.1,MeetB063.least⟩
  · exact ⟨MeetB064.witness,161220,by decide +kernel,MeetB064.primitive,by decide,
       atMeetB064,MeetB064.transferred.1,MeetB064.least⟩
  · exact ⟨MeetB065.witness,161204,by decide +kernel,MeetB065.primitive,by decide,
       atMeetB065,MeetB065.transferred.1,MeetB065.least⟩
  · exact ⟨MeetB066.witness,163192,by decide +kernel,MeetB066.primitive,by decide,
       atMeetB066,MeetB066.transferred.1,MeetB066.least⟩
  · exact ⟨MeetB067.witness,161312,by decide +kernel,MeetB067.primitive,by decide,
       atMeetB067,MeetB067.transferred.1,MeetB067.least⟩
  · exact ⟨MeetB068.witness,161204,by decide +kernel,MeetB068.primitive,by decide,
       atMeetB068,MeetB068.transferred.1,MeetB068.least⟩
  · exact ⟨MeetB069.witness,161220,by decide +kernel,MeetB069.primitive,by decide,
       atMeetB069,MeetB069.transferred.1,MeetB069.least⟩
  · exact ⟨MeetB070.witness,161200,by decide +kernel,MeetB070.primitive,by decide,
       atMeetB070,MeetB070.transferred.1,MeetB070.least⟩
  · exact ⟨MeetB071.witness,161200,by decide +kernel,MeetB071.primitive,by decide,
       atMeetB071,MeetB071.transferred.1,MeetB071.least⟩
  · exact ⟨MeetB072.witness,163192,by decide +kernel,MeetB072.primitive,by decide,
       atMeetB072,MeetB072.transferred.1,MeetB072.least⟩
  · exact ⟨MeetB073.witness,161312,by decide +kernel,MeetB073.primitive,by decide,
       atMeetB073,MeetB073.transferred.1,MeetB073.least⟩
  · exact ⟨MeetB074.witness,161220,by decide +kernel,MeetB074.primitive,by decide,
       atMeetB074,MeetB074.transferred.1,MeetB074.least⟩
  · exact ⟨Meet4239.witness,161204,by decide +kernel,Meet4239.primitive,by decide,
       atMeet4239,Meet4239.transferred.1,Meet4239.least⟩
  · exact ⟨MeetB076.witness,161312,by decide +kernel,MeetB076.primitive,by decide,
       atMeetB076,MeetB076.transferred.1,MeetB076.least⟩
  · exact ⟨MeetB077.witness,163192,by decide +kernel,MeetB077.primitive,by decide,
       atMeetB077,MeetB077.transferred.1,MeetB077.least⟩
  · exact ⟨MeetB078.witness,161300,by decide +kernel,MeetB078.primitive,by decide,
       atMeetB078,MeetB078.transferred.1,MeetB078.least⟩
  · exact ⟨MeetB079.witness,161300,by decide +kernel,MeetB079.primitive,by decide,
       atMeetB079,MeetB079.transferred.1,MeetB079.least⟩
  · exact ⟨Meet4240.witness,161204,by decide +kernel,Meet4240.primitive,by decide,
       atMeet4240,Meet4240.transferred.1,Meet4240.least⟩
  · exact ⟨MeetB081.witness,161220,by decide +kernel,MeetB081.primitive,by decide,
       atMeetB081,MeetB081.transferred.1,MeetB081.least⟩
  · exact ⟨MeetB082.witness,161200,by decide +kernel,MeetB082.primitive,by decide,
       atMeetB082,MeetB082.transferred.1,MeetB082.least⟩
  · exact ⟨MeetB083.witness,161200,by decide +kernel,MeetB083.primitive,by decide,
       atMeetB083,MeetB083.transferred.1,MeetB083.least⟩
  · exact ⟨MeetB084.witness,161220,by decide +kernel,MeetB084.primitive,by decide,
       atMeetB084,MeetB084.transferred.1,MeetB084.least⟩
  · exact ⟨Meet4241.witness,161204,by decide +kernel,Meet4241.primitive,by decide,
       atMeet4241,Meet4241.transferred.1,Meet4241.least⟩
  · exact ⟨MeetB086.witness,163192,by decide +kernel,MeetB086.primitive,by decide,
       atMeetB086,MeetB086.transferred.1,MeetB086.least⟩
  · exact ⟨MeetB087.witness,161312,by decide +kernel,MeetB087.primitive,by decide,
       atMeetB087,MeetB087.transferred.1,MeetB087.least⟩
  · exact ⟨MeetB088.witness,161200,by decide +kernel,MeetB088.primitive,by decide,
       atMeetB088,MeetB088.transferred.1,MeetB088.least⟩
  · exact ⟨MeetB089.witness,161200,by decide +kernel,MeetB089.primitive,by decide,
       atMeetB089,MeetB089.transferred.1,MeetB089.least⟩
  · exact ⟨MeetB090.witness,161204,by decide +kernel,MeetB090.primitive,by decide,
       atMeetB090,MeetB090.transferred.1,MeetB090.least⟩
  · exact ⟨MeetB091.witness,161220,by decide +kernel,MeetB091.primitive,by decide,
       atMeetB091,MeetB091.transferred.1,MeetB091.least⟩
  · exact ⟨MeetB092.witness,175196,by decide +kernel,MeetB092.primitive,by decide,
       atMeetB092,MeetB092.transferred.1,MeetB092.least⟩
  · exact ⟨MeetB093.witness,182092,by decide +kernel,MeetB093.primitive,by decide,
       atMeetB093,MeetB093.transferred.1,MeetB093.least⟩
  · exact ⟨MeetB094.witness,163380,by decide +kernel,MeetB094.primitive,by decide,
       atMeetB094,MeetB094.transferred.1,MeetB094.least⟩
  · exact ⟨MeetB095.witness,161552,by decide +kernel,MeetB095.primitive,by decide,
       atMeetB095,MeetB095.transferred.1,MeetB095.least⟩
  · exact ⟨MeetB096.witness,163192,by decide +kernel,MeetB096.primitive,by decide,
       atMeetB096,MeetB096.transferred.1,MeetB096.least⟩
  · exact ⟨MeetB097.witness,161312,by decide +kernel,MeetB097.primitive,by decide,
       atMeetB097,MeetB097.transferred.1,MeetB097.least⟩
  · exact ⟨MeetB098.witness,161220,by decide +kernel,MeetB098.primitive,by decide,
       atMeetB098,MeetB098.transferred.1,MeetB098.least⟩
  · exact ⟨Meet4242.witness,161204,by decide +kernel,Meet4242.primitive,by decide,
       atMeet4242,Meet4242.transferred.1,Meet4242.least⟩
  · exact ⟨MeetB100.witness,161312,by decide +kernel,MeetB100.primitive,by decide,
       atMeetB100,MeetB100.transferred.1,MeetB100.least⟩
  · exact ⟨MeetB101.witness,163192,by decide +kernel,MeetB101.primitive,by decide,
       atMeetB101,MeetB101.transferred.1,MeetB101.least⟩
  · exact ⟨MeetB102.witness,161300,by decide +kernel,MeetB102.primitive,by decide,
       atMeetB102,MeetB102.transferred.1,MeetB102.least⟩
  · exact ⟨MeetB103.witness,161300,by decide +kernel,MeetB103.primitive,by decide,
       atMeetB103,MeetB103.transferred.1,MeetB103.least⟩
  · exact ⟨MeetB104.witness,161220,by decide +kernel,MeetB104.primitive,by decide,
       atMeetB104,MeetB104.transferred.1,MeetB104.least⟩
  · exact ⟨Meet4243.witness,161204,by decide +kernel,Meet4243.primitive,by decide,
       atMeet4243,Meet4243.transferred.1,Meet4243.least⟩
  · exact ⟨MeetB106.witness,163192,by decide +kernel,MeetB106.primitive,by decide,
       atMeetB106,MeetB106.transferred.1,MeetB106.least⟩
  · exact ⟨MeetB107.witness,161312,by decide +kernel,MeetB107.primitive,by decide,
       atMeetB107,MeetB107.transferred.1,MeetB107.least⟩
  · exact ⟨Meet4244.witness,161204,by decide +kernel,Meet4244.primitive,by decide,
       atMeet4244,Meet4244.transferred.1,Meet4244.least⟩
  · exact ⟨MeetB109.witness,161220,by decide +kernel,MeetB109.primitive,by decide,
       atMeetB109,MeetB109.transferred.1,MeetB109.least⟩
  · exact ⟨MeetB110.witness,161200,by decide +kernel,MeetB110.primitive,by decide,
       atMeetB110,MeetB110.transferred.1,MeetB110.least⟩
  · exact ⟨MeetB111.witness,161200,by decide +kernel,MeetB111.primitive,by decide,
       atMeetB111,MeetB111.transferred.1,MeetB111.least⟩
  · exact ⟨MeetB112.witness,161312,by decide +kernel,MeetB112.primitive,by decide,
       atMeetB112,MeetB112.transferred.1,MeetB112.least⟩
  · exact ⟨MeetB113.witness,163192,by decide +kernel,MeetB113.primitive,by decide,
       atMeetB113,MeetB113.transferred.1,MeetB113.least⟩
  · exact ⟨MeetB114.witness,161300,by decide +kernel,MeetB114.primitive,by decide,
       atMeetB114,MeetB114.transferred.1,MeetB114.least⟩
  · exact ⟨MeetB115.witness,161300,by decide +kernel,MeetB115.primitive,by decide,
       atMeetB115,MeetB115.transferred.1,MeetB115.least⟩
  · exact ⟨MeetB116.witness,163192,by decide +kernel,MeetB116.primitive,by decide,
       atMeetB116,MeetB116.transferred.1,MeetB116.least⟩
  · exact ⟨MeetB117.witness,161312,by decide +kernel,MeetB117.primitive,by decide,
       atMeetB117,MeetB117.transferred.1,MeetB117.least⟩
  · exact ⟨MeetB118.witness,161220,by decide +kernel,MeetB118.primitive,by decide,
       atMeetB118,MeetB118.transferred.1,MeetB118.least⟩
  · exact ⟨Meet4245.witness,161204,by decide +kernel,Meet4245.primitive,by decide,
       atMeet4245,Meet4245.transferred.1,Meet4245.least⟩
  · exact ⟨MeetB120.witness,161300,by decide +kernel,MeetB120.primitive,by decide,
       atMeetB120,MeetB120.transferred.1,MeetB120.least⟩
  · exact ⟨MeetB121.witness,161300,by decide +kernel,MeetB121.primitive,by decide,
       atMeetB121,MeetB121.transferred.1,MeetB121.least⟩
  · exact ⟨MeetB122.witness,161312,by decide +kernel,MeetB122.primitive,by decide,
       atMeetB122,MeetB122.transferred.1,MeetB122.least⟩
  · exact ⟨MeetB123.witness,163192,by decide +kernel,MeetB123.primitive,by decide,
       atMeetB123,MeetB123.transferred.1,MeetB123.least⟩
  · exact ⟨MeetB124.witness,161292,by decide +kernel,MeetB124.primitive,by decide,
       atMeetB124,MeetB124.transferred.1,MeetB124.least⟩
  · exact ⟨MeetB125.witness,161292,by decide +kernel,MeetB125.primitive,by decide,
       atMeetB125,MeetB125.transferred.1,MeetB125.least⟩
  · exact ⟨MeetB126.witness,161292,by decide +kernel,MeetB126.primitive,by decide,
       atMeetB126,MeetB126.transferred.1,MeetB126.least⟩
  · exact ⟨MeetB127.witness,161292,by decide +kernel,MeetB127.primitive,by decide,
       atMeetB127,MeetB127.transferred.1,MeetB127.least⟩

#print axioms every
end SevenBits
