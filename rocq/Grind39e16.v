Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 23). *)
Lemma NUM71X157 : 2589186772 = 2 * 1294593384 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
