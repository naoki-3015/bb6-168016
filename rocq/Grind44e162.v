Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 244). *)
Lemma NUM76X410 : 169607744 = 2 * 84803870 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
