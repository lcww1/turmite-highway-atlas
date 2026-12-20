import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-192,-626,10,9⟩,0xe0fc3fcffbffffffcff3fc,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 378908364
def period : Nat := 168

def a0 : Packed := ⟨(-186,-618),.south,0x1030300000000000000010202030000000000000102030607060000000001020307080606000000010203030808020100000103020204040301000001010101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-184,-622),.north,0x305030000000000000003040203000000000000010305070807000000000103050a0b0807000000010406060b0a030100010204050405050301000103020203010000000001010101010100000000000000000000000000⟩
def a128 : Packed := ⟨(-192,-622),.north,0x306040000000000000004050304000000000001020305090a07000000010203060b0d0b08000001030607060c0e060100010307080606060502000103030707010000000001010103030100000000000000000000000000⟩
def a168 : Packed := ⟨(-184,-620),.south,0x306040000000000010205050304000000000103030305090a07000001020203060b0d0b08000102030607060c0e070201020307080606070602010203030808020100000103020204040301000001010101000001010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a168 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a168 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a168 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRRRRRR.blank_if_entry
