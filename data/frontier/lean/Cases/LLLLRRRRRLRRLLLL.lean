import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRRRLRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨324,-287,10,11⟩,0x3c0f83e0fc3f8ff1fe1fc3f07c0e,⟨[.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.right,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 293985500
def period : Nat := 284

def a0 : Packed := ⟨(324,-286),.north,0x202020000000000000002080804000000000000030a0e0a050000000000030a00010c060000000002090003030e0700000000050c020406010800000000060d040608040000000000070006070a00000000000008030900⟩
def a64 : Packed := ⟨(332,-280),.north,0x4040200000000000000050c0a05000000000001060e110c060000000001060d02020d0700000001030a010304100800000000050c030507030900000000060e050609050000000000070107080b00000000000008040a00⟩
def a128 : Packed := ⟨(328,-282),.north,0x20202020000000000000208080400000000000002090e0a050000000000020910110c060000000002091003020d0700000002050c020405100800000000060d0406070309000000000710060609050000000000080308080b00000000000009050a00⟩
def a192 : Packed := ⟨(332,-278),.north,0x4040202000000000001060c0a05000000000001040c110c060000000000030a11120d07000000000209100304100800000002050c030507130900000000060e050609050900000000071107080b05000000000008040a090b00000000000009050a00⟩
def a256 : Packed := ⟨(330,-282),.south,0x202020200000000000002080804020000000000030a0e0a050000000000030a10110c060000000002091013120d0700000002050b110304100800000002050c030507130900000000060e050609050900000000071107080b05000000000008040a090b00000000000009050a00⟩
def a284 : Packed := ⟨(326,-284),.north,0x202020200000000000002080804020000000000030a0e0a050000000000030a10110c060000000002091013130e0700000002050c120406110800000002060d040608140900000000071006070a050900000000081309090b05000000000009050a090b00000000000009050a00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRRRLRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRRLRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRRLRRLLLL.blank_if_entry
