(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69fx. *)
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
               Grind37g111.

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

Lemma CASCADE69fx : forall w,
  hsteps (HB [50702; 9618; 1721; 1006; 211; 111; 35; 20; 0] 80824 1 15933 (repeat (1, 2) 287104 ++ (166261, 2) :: (1, 1) :: repeat (1, 2) 1601616 ++ (8502179, 2) :: (1, 1) :: repeat (1, 2) 24547216 ++ (51478806, 2) :: (1, 1) :: repeat (1, 2) 218388371 ++ (325197965, 2) :: (1, 1) :: repeat (1, 2) 1337309012 ++ (130744078, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [50702; 9618; 1721; 1006; 211; 111; 35; 20; 0] 367928 1 590141 ((166261, 2) :: (1, 1) :: repeat (1, 2) 1601616 ++ (8502179, 2) :: (1, 1) :: repeat (1, 2) 24547216 ++ (51478806, 2) :: (1, 1) :: repeat (1, 2) 218388371 ++ (325197965, 2) :: (1, 1) :: repeat (1, 2) 1337309012 ++ (130744078, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  replace 367928 with (80824 + 287104)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 590141 with (15933 + 2 * 287104)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 5166: M pop12 (287104,) *)
  apply (pop12 287104 [50702; 9618; 1721; 1006; 211; 111; 35; 20; 0] 80824 15933 ((166261, 2) :: (1, 1) :: repeat (1, 2) 1601616 ++ (8502179, 2) :: (1, 1) :: repeat (1, 2) 24547216 ++ (51478806, 2) :: (1, 1) :: repeat (1, 2) 218388371 ++ (325197965, 2) :: (1, 1) :: repeat (1, 2) 1337309012 ++ (130744078, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69fy: steps 5167-5172 of the CASCADE69 chain. *)
