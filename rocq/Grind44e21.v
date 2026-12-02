Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 117). *)
Lemma NUM76X829 : 3515365820 = 2 * 1757682908 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
