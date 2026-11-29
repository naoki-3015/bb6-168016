(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67dq. *)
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
               Grind35g73.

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

Lemma CASCADE67dq : forall w,
  hsteps (HB [50795; 26807; 6591; 3565; 1071; 579; 151; 83; 33; 19; 0] 30755 1 3 (repeat (1, 2) 167462 ++ (1813076, 2) :: (1, 1) :: repeat (1, 2) 4770822 ++ (2181329, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [50795; 26807; 6591; 3565; 1071; 579; 151; 83; 33; 19; 0] 198217 1 334927 ((1813076, 2) :: (1, 1) :: repeat (1, 2) 4770822 ++ (2181329, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 198217 with (30755 + 167462)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 334927 with (3 + 2 * 167462)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3603: M pop12 (167462,) *)
  apply (pop12 167462 [50795; 26807; 6591; 3565; 1071; 579; 151; 83; 33; 19; 0] 30755 3 ((1813076, 2) :: (1, 1) :: repeat (1, 2) 4770822 ++ (2181329, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67dr: steps 3604-3659 of the CASCADE67 chain. *)
