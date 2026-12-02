Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 227). *)
Lemma NUM76X37 : 182364128 = 2 * 1775499 + 178813130.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
