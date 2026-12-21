import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRRLLLLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-863,819,8,12⟩,0x1f7f7f7f7fffff1f1f0e0f03,⟨[.left,.left,.right,.left,.right,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 2938419929
def period : Nat := 252

def a0 : Packed := ⟨(-859,822),.west,0x2020202000000000205050200000005050704000000070d0a07040000000f0008080601000000000008060100000000000703010000000000000301000000000000040000000000000000000000⟩
def a64 : Packed := ⟨(-859,826),.west,0x20202020000000104070602000000070a0a07020000070e0d0a080401000f00080a0a0401000000000a0a0300000000000906030000000000000402000000000000040000000000000000000000⟩
def a128 : Packed := ⟨(-861,828),.east,0x202000002020000020504040402000001070c0802000000070f10070200000811120e0904010010030a0b0b0401000000000a0a0300000000000906030000000000000402000000000000040000000000000000000000⟩
def a192 : Packed := ⟨(-859,828),.east,0x202000002020000020504050502000001070c0905020000070f10070605010811120f0a07050110030a0c0e0702000000000a0c0702000000000906060300000000000506030000000000050302000000000000000000⟩
def a252 : Packed := ⟨(-861,824),.west,0x2020202000202000205050200020505050704000001070d0a07040000070f10080806010811120f0a08060110030a0c0f0703010000000b0d0703010000000a07070400000000000608040000000000050405020000000000000202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a252 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a252 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a252 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRRLLLLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLLLLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLLLLRRLR.blank_if_entry
