Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 322). *)
Lemma NUM76X21 : 51104427 = 2 * 25552212 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
