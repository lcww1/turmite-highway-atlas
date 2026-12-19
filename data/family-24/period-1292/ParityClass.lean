import SevenBits
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability SevenBits
namespace ParityClass
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bit (xs : List Rotor) (i : Nat) := (xs.take i).count .left % 2
def weight (xs : List Rotor) := ((List.range 6).map fun i => bit xs (i+1)).sum
def predict (xs : List Rotor) : Nat :=
  match weight xs, bit xs 7 with
  | 2,0 => 161312
  | 2,1 => 163192
  | 3,0 => 161220
  | 3,1 => 161204
  | _,_ => 0

def Match (xs : List Rotor) : Prop :=
  let t := predict xs
  ∃ w : Word, w.turns = stem ++ xs ∧ Primitive w ∧
    Exchange.At w t (8,-20) .south (tape t) ∧
    RawEntry w Meet4232.split t Meet4232.frame ∧
    Highway (fun i => orbit w (t+i)) 1212 (2,-2)

theorem four (a b c d e f g : Rotor) (h : predict [a,b,c,d,e,f,g] ≠ 0) :
    Match [a,b,c,d,e,f,g] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g
  · exact ⟨Meet4232.witness,by decide +kernel,Meet4232.primitive,
       atMeet4232,Meet4232.transferred.1,Meet4232.least⟩
  · exact ⟨MeetB001.witness,by decide +kernel,MeetB001.primitive,
       atMeetB001,MeetB001.transferred.1,MeetB001.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB004.witness,by decide +kernel,MeetB004.primitive,
       atMeetB004,MeetB004.transferred.1,MeetB004.least⟩
  · exact ⟨Meet4233.witness,by decide +kernel,Meet4233.primitive,
       atMeet4233,Meet4233.transferred.1,Meet4233.least⟩
  · exact ⟨MeetB006.witness,by decide +kernel,MeetB006.primitive,
       atMeetB006,MeetB006.transferred.1,MeetB006.least⟩
  · exact ⟨MeetB007.witness,by decide +kernel,MeetB007.primitive,
       atMeetB007,MeetB007.transferred.1,MeetB007.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨Meet4234.witness,by decide +kernel,Meet4234.primitive,
       atMeet4234,Meet4234.transferred.1,Meet4234.least⟩
  · exact ⟨MeetB011.witness,by decide +kernel,MeetB011.primitive,
       atMeetB011,MeetB011.transferred.1,MeetB011.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB016.witness,by decide +kernel,MeetB016.primitive,
       atMeetB016,MeetB016.transferred.1,MeetB016.least⟩
  · exact ⟨Meet4235.witness,by decide +kernel,Meet4235.primitive,
       atMeet4235,Meet4235.transferred.1,Meet4235.least⟩
  · exact ⟨MeetB018.witness,by decide +kernel,MeetB018.primitive,
       atMeetB018,MeetB018.transferred.1,MeetB018.least⟩
  · exact ⟨MeetB019.witness,by decide +kernel,MeetB019.primitive,
       atMeetB019,MeetB019.transferred.1,MeetB019.least⟩
  · exact ⟨MeetB020.witness,by decide +kernel,MeetB020.primitive,
       atMeetB020,MeetB020.transferred.1,MeetB020.least⟩
  · exact ⟨MeetB021.witness,by decide +kernel,MeetB021.primitive,
       atMeetB021,MeetB021.transferred.1,MeetB021.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB024.witness,by decide +kernel,MeetB024.primitive,
       atMeetB024,MeetB024.transferred.1,MeetB024.least⟩
  · exact ⟨MeetB025.witness,by decide +kernel,MeetB025.primitive,
       atMeetB025,MeetB025.transferred.1,MeetB025.least⟩
  · exact ⟨MeetB026.witness,by decide +kernel,MeetB026.primitive,
       atMeetB026,MeetB026.transferred.1,MeetB026.least⟩
  · exact ⟨Meet4236.witness,by decide +kernel,Meet4236.primitive,
       atMeet4236,Meet4236.transferred.1,Meet4236.least⟩
  · exact ⟨MeetB028.witness,by decide +kernel,MeetB028.primitive,
       atMeetB028,MeetB028.transferred.1,MeetB028.least⟩
  · exact ⟨MeetB029.witness,by decide +kernel,MeetB029.primitive,
       atMeetB029,MeetB029.transferred.1,MeetB029.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨Meet4237.witness,by decide +kernel,Meet4237.primitive,
       atMeet4237,Meet4237.transferred.1,Meet4237.least⟩
  · exact ⟨MeetB035.witness,by decide +kernel,MeetB035.primitive,
       atMeetB035,MeetB035.transferred.1,MeetB035.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨Meet4238.witness,by decide +kernel,Meet4238.primitive,
       atMeet4238,Meet4238.transferred.1,Meet4238.least⟩
  · exact ⟨MeetB041.witness,by decide +kernel,MeetB041.primitive,
       atMeetB041,MeetB041.transferred.1,MeetB041.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB044.witness,by decide +kernel,MeetB044.primitive,
       atMeetB044,MeetB044.transferred.1,MeetB044.least⟩
  · exact ⟨MeetB045.witness,by decide +kernel,MeetB045.primitive,
       atMeetB045,MeetB045.transferred.1,MeetB045.least⟩
  · exact ⟨MeetB046.witness,by decide +kernel,MeetB046.primitive,
       atMeetB046,MeetB046.transferred.1,MeetB046.least⟩
  · exact ⟨MeetB047.witness,by decide +kernel,MeetB047.primitive,
       atMeetB047,MeetB047.transferred.1,MeetB047.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB054.witness,by decide +kernel,MeetB054.primitive,
       atMeetB054,MeetB054.transferred.1,MeetB054.least⟩
  · exact ⟨MeetB055.witness,by decide +kernel,MeetB055.primitive,
       atMeetB055,MeetB055.transferred.1,MeetB055.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB064.witness,by decide +kernel,MeetB064.primitive,
       atMeetB064,MeetB064.transferred.1,MeetB064.least⟩
  · exact ⟨MeetB065.witness,by decide +kernel,MeetB065.primitive,
       atMeetB065,MeetB065.transferred.1,MeetB065.least⟩
  · exact ⟨MeetB066.witness,by decide +kernel,MeetB066.primitive,
       atMeetB066,MeetB066.transferred.1,MeetB066.least⟩
  · exact ⟨MeetB067.witness,by decide +kernel,MeetB067.primitive,
       atMeetB067,MeetB067.transferred.1,MeetB067.least⟩
  · exact ⟨MeetB068.witness,by decide +kernel,MeetB068.primitive,
       atMeetB068,MeetB068.transferred.1,MeetB068.least⟩
  · exact ⟨MeetB069.witness,by decide +kernel,MeetB069.primitive,
       atMeetB069,MeetB069.transferred.1,MeetB069.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB072.witness,by decide +kernel,MeetB072.primitive,
       atMeetB072,MeetB072.transferred.1,MeetB072.least⟩
  · exact ⟨MeetB073.witness,by decide +kernel,MeetB073.primitive,
       atMeetB073,MeetB073.transferred.1,MeetB073.least⟩
  · exact ⟨MeetB074.witness,by decide +kernel,MeetB074.primitive,
       atMeetB074,MeetB074.transferred.1,MeetB074.least⟩
  · exact ⟨Meet4239.witness,by decide +kernel,Meet4239.primitive,
       atMeet4239,Meet4239.transferred.1,Meet4239.least⟩
  · exact ⟨MeetB076.witness,by decide +kernel,MeetB076.primitive,
       atMeetB076,MeetB076.transferred.1,MeetB076.least⟩
  · exact ⟨MeetB077.witness,by decide +kernel,MeetB077.primitive,
       atMeetB077,MeetB077.transferred.1,MeetB077.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨Meet4240.witness,by decide +kernel,Meet4240.primitive,
       atMeet4240,Meet4240.transferred.1,Meet4240.least⟩
  · exact ⟨MeetB081.witness,by decide +kernel,MeetB081.primitive,
       atMeetB081,MeetB081.transferred.1,MeetB081.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB084.witness,by decide +kernel,MeetB084.primitive,
       atMeetB084,MeetB084.transferred.1,MeetB084.least⟩
  · exact ⟨Meet4241.witness,by decide +kernel,Meet4241.primitive,
       atMeet4241,Meet4241.transferred.1,Meet4241.least⟩
  · exact ⟨MeetB086.witness,by decide +kernel,MeetB086.primitive,
       atMeetB086,MeetB086.transferred.1,MeetB086.least⟩
  · exact ⟨MeetB087.witness,by decide +kernel,MeetB087.primitive,
       atMeetB087,MeetB087.transferred.1,MeetB087.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB090.witness,by decide +kernel,MeetB090.primitive,
       atMeetB090,MeetB090.transferred.1,MeetB090.least⟩
  · exact ⟨MeetB091.witness,by decide +kernel,MeetB091.primitive,
       atMeetB091,MeetB091.transferred.1,MeetB091.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB096.witness,by decide +kernel,MeetB096.primitive,
       atMeetB096,MeetB096.transferred.1,MeetB096.least⟩
  · exact ⟨MeetB097.witness,by decide +kernel,MeetB097.primitive,
       atMeetB097,MeetB097.transferred.1,MeetB097.least⟩
  · exact ⟨MeetB098.witness,by decide +kernel,MeetB098.primitive,
       atMeetB098,MeetB098.transferred.1,MeetB098.least⟩
  · exact ⟨Meet4242.witness,by decide +kernel,Meet4242.primitive,
       atMeet4242,Meet4242.transferred.1,Meet4242.least⟩
  · exact ⟨MeetB100.witness,by decide +kernel,MeetB100.primitive,
       atMeetB100,MeetB100.transferred.1,MeetB100.least⟩
  · exact ⟨MeetB101.witness,by decide +kernel,MeetB101.primitive,
       atMeetB101,MeetB101.transferred.1,MeetB101.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB104.witness,by decide +kernel,MeetB104.primitive,
       atMeetB104,MeetB104.transferred.1,MeetB104.least⟩
  · exact ⟨Meet4243.witness,by decide +kernel,Meet4243.primitive,
       atMeet4243,Meet4243.transferred.1,Meet4243.least⟩
  · exact ⟨MeetB106.witness,by decide +kernel,MeetB106.primitive,
       atMeetB106,MeetB106.transferred.1,MeetB106.least⟩
  · exact ⟨MeetB107.witness,by decide +kernel,MeetB107.primitive,
       atMeetB107,MeetB107.transferred.1,MeetB107.least⟩
  · exact ⟨Meet4244.witness,by decide +kernel,Meet4244.primitive,
       atMeet4244,Meet4244.transferred.1,Meet4244.least⟩
  · exact ⟨MeetB109.witness,by decide +kernel,MeetB109.primitive,
       atMeetB109,MeetB109.transferred.1,MeetB109.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB112.witness,by decide +kernel,MeetB112.primitive,
       atMeetB112,MeetB112.transferred.1,MeetB112.least⟩
  · exact ⟨MeetB113.witness,by decide +kernel,MeetB113.primitive,
       atMeetB113,MeetB113.transferred.1,MeetB113.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB116.witness,by decide +kernel,MeetB116.primitive,
       atMeetB116,MeetB116.transferred.1,MeetB116.least⟩
  · exact ⟨MeetB117.witness,by decide +kernel,MeetB117.primitive,
       atMeetB117,MeetB117.transferred.1,MeetB117.least⟩
  · exact ⟨MeetB118.witness,by decide +kernel,MeetB118.primitive,
       atMeetB118,MeetB118.transferred.1,MeetB118.least⟩
  · exact ⟨Meet4245.witness,by decide +kernel,Meet4245.primitive,
       atMeet4245,Meet4245.transferred.1,Meet4245.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨MeetB122.witness,by decide +kernel,MeetB122.primitive,
       atMeetB122,MeetB122.transferred.1,MeetB122.least⟩
  · exact ⟨MeetB123.witness,by decide +kernel,MeetB123.primitive,
       atMeetB123,MeetB123.transferred.1,MeetB123.least⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim

#print axioms four
end ParityClass
