import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRRRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-30,-1543,13,9⟩,0x700ffc7ff3fffffffff7ff3ff9ff0,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.right,.right,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 6682543034
def period : Nat := 236

def a0 : Packed := ⟨(-21,-1535),.south,0x20505000000000000000000000204040505050508000000000002040504040405090e00000000020503030404070b0e0a0400000202010102060a0b08050200000000000002060705020200000000000000020201010000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-23,-1541),.north,0x307060000000000000000000003050506060606090000000000020405050505080c0f00000000020503030405090e100b0500000202010103070b0e0b070300000000000003080a08040300000000000000030403020000000000000000010100000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-27,-1539),.south,0x307060000000000000000000004060506060606090000000001030506060606090c0f000000010305050505070b0f100b0500020503030404080c0e0b0703000202010102060a0b08040300000000000002060705020000000000000000020201010000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-23,-1541),.south,0x307060000000000000000000004060506060606090000000001030506060606090c0f000000010305050505080c0f100b0500020503030405090e100b0703000202010204070b0e0a0403000000000001050a0b08050200000000000002060705020202000000000000020201010000000000⟩
def a236 : Packed := ⟨(-19,-1537),.south,0x307060000000000000000020305060506060606090000000205050506060606090c0f000002040405050505080c0f100b0502040504040405090e100b0703020503030404070b0e0a0403000202010102060a0b08050200000000000002060705020202000000000000020201010000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLRRRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRRRLLR.blank_if_entry
