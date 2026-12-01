Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s12476 : 3998475681 <= 4305717145.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75s17342 : 4993276 + 2 <= 15438326.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
