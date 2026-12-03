Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 845). *)
Lemma NUM78X421 : 119376738 = 2 * 59688367 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
