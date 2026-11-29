(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68do. *)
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
               Grind36s Grind36g70.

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

Lemma CASCADE68do : forall w,
  hsteps (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 1 5585562712 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179253 1 5585562714 ((1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  rewrite S68rdo1.
  rewrite S68rdo2.
  (* step 3556: M pop12 (1,) *)
  apply (pop12 1 [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 5585562712 ((1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); exact S68rdo3.
Qed.

(* CASCADE68dp: steps 3557-3557 of the CASCADE68 chain. *)
