(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69b. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind37s Grind37.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE69b : forall w,
  hsteps (HB [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 506611408 1 799795987 (repeat (1, 2) 4658305774 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 5164917182 1 10116407535 ((21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  rewrite S69rb1.
  rewrite S69rb2.
  (* step 9: M pop12 (4658305774,) *)
  apply (pop12 4658305774 [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 506611408 799795987 ((21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact S69rb3.
Qed.

(* CASCADE69c: steps 10-23 of the CASCADE69 chain. *)
