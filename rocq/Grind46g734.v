(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78aqz. *)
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
               Grind46e179 Grind46e218 Grind46g733.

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

Lemma CASCADE78aqz : forall w,
  hsteps (HB [450237; 75123; 12643; 3099; 1621; 225; 40; 14; 5] 746393 1 514688 ((1, 1) :: repeat (1, 2) 2282683 ++ (10502598, 2) :: (1, 1) :: repeat (1, 2) 84903962 ++ (523282018, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [450237; 75123; 12643; 3099; 1621; 225; 40; 14; 5] 746394 1 514689 (repeat (1, 2) 2282683 ++ (10502598, 2) :: (1, 1) :: repeat (1, 2) 84903962 ++ (523282018, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  (* step 30503: P POP *)
  rewrite NUM78X4214.
  rewrite NUM78X4215.
  apply (sPOP1 [450237; 75123; 12643; 3099; 1621; 225; 40; 14; 5] 746393 514688 (repeat (1, 2) 2282683 ++ (10502598, 2) :: (1, 1) :: repeat (1, 2) 84903962 ++ (523282018, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78ara: steps 30504-30504 of the CASCADE78 chain. *)
