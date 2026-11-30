(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72fy. *)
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
               Grind40s Grind40g110.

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

Lemma CASCADE72fy : forall w,
  hsteps (HB [7868203; 3400409; 2151132; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 14935774 1 1598606 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [7868203; 3400409; 2151132; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 14935775 1 1598608 ((1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  rewrite S72rfy1.
  rewrite S72rfy2.
  (* step 5149: M pop12 (1,) *)
  apply (pop12 1 [7868203; 3400409; 2151132; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 14935774 1598606 ((1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); exact S72rfy3.
Qed.

(* CASCADE72fz: steps 5150-5150 of the CASCADE72 chain. *)
