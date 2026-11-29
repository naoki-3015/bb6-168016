(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67cr. *)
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
               Grind35e4 Grind35e67 Grind35e8 Grind35e9 Grind35m3 Grind35g63.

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

Lemma CASCADE67cr : forall w,
  hsteps (HB [219723; 6015; 3793; 513; 328; 41; 14; 5] 2325376 1 4642005 ((1701791, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [2325376; 219723; 6015; 3793; 513; 328; 41; 14; 5] 4642004 1 1701790 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 2530: sTUP *)
  apply (hsteps_trans _ (HC [219723; 6015; 3793; 513; 328; 41; 14; 5] 2325376 4642004 2 ((1701789, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X366.
    rewrite NUM67X367.
    apply (sTUP [219723; 6015; 3793; 513; 328; 41; 14; 5] 2325376 4642005 1701791 2 ((1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2531: hGRIND_even 2321000 *)
  apply (hsteps_trans _ (HB [219723; 6015; 3793; 513; 328; 41; 14; 5] 2325375 1 4642004 ((2, 2) :: (1701789, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X368.
    rewrite NUM67X369.
    apply (hGRIND_even 2321000 [219723; 6015; 3793; 513; 328; 41; 14; 5] 2325375 ((1701789, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u2531 | exact P67s2531].
  }
  (* step 2532: P TUP2_1 *)
  apply (hsteps_trans _ (HC [2325376; 219723; 6015; 3793; 513; 328; 41; 14; 5] 4642004 1 2 ((1701787, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X370.
    rewrite NUM67X371.
    rewrite NUM67X372.
    apply (sTUP2_1 [219723; 6015; 3793; 513; 328; 41; 14; 5] 2325375 4642003 1701789 ((1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2533: P TDN *)
  apply (hsteps_trans _ (HB [2325376; 219723; 6015; 3793; 513; 328; 41; 14; 5] 4642004 1 4 ((1701787, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [2325376; 219723; 6015; 3793; 513; 328; 41; 14; 5] 4642004 ((1701787, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 2534: sTUP *)
  apply (hsteps_trans _ (HC [2325376; 219723; 6015; 3793; 513; 328; 41; 14; 5] 4642004 3 2 ((1701785, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X373.
    apply (sTUP [2325376; 219723; 6015; 3793; 513; 328; 41; 14; 5] 4642004 4 1701787 2 ((1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2535: CLEANG_odd 850891 *)
  rewrite NUM67X374.
  rewrite NUM67X375.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) by sec_eq.
  apply (CLEANG_odd 850891 [2325376; 219723; 6015; 3793; 513; 328; 41; 14; 5] 4642004 ((1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67cs: steps 2536-2536 of the CASCADE67 chain. *)
