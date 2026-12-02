Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 136). *)
Lemma NUM76X850 : 1600388725 = 1600388727 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
