Require Import Arith Lia.
Require Import Grind44h.
Lemma P76s8210 : 10038797512 + 2 <= 86002023470.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P76s2303 : 17277820 + 1 <= 17955718.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
