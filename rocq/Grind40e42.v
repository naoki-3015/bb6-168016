Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 136). *)
Lemma NUM72X551 : 553105749 = 2 * 38418317 + 476269115.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
