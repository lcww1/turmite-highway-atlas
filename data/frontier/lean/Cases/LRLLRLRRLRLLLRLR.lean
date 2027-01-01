import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3664,-2255,10,11⟩,0x70fc7f7fdff7fc7f1ffffffcff,⟨[.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 87443872520
def period : Nat := 248

def a0 : Packed := ⟨(-3656,-2248),.south,0x1000000000000090604010000000000010c060201000000090c0d0c080201000000060a08080904010000000106070606030100000000000504020100000000000000000000000000000101000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-3662,-2252),.north,0x1000000000000090605020000000000010d0905020000000a0d0d0e0c0502000000070c090a0b05020000000207080809060200000000000506050503000000000000010101020100000101000000000101000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-3658,-2254),.south,0x1000000000000090605020000000000010d0905020000000a0d0d0e0c0502000000070c090a0b05020000000207090909060301000000000608060606030100000001050606060301010303030304040201000102020100000000000000000000000000000000⟩
def a192 : Packed := ⟨(-3662,-2246),.south,0x2020100000000090605040301000000010d0905040301000a0d0d0e0d0604030100070c090a0c09060100000207090a0b0b070100000000060a080808030100000001060706060301010303030405040201000102020302000000000000000001010000000000⟩
def a248 : Packed := ⟨(-3658,-2250),.south,0x20201000000000a070505040100000002110c06060401000a0d0e12120906040100070c0a0d110c060201000207090c0d0c080201000000060a080809040100000001060706060301010303030405040201000102020302000000000000000001010000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a248 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a248 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a248 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLR
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLR.blank_if_entry
