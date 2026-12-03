Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 841). *)
Lemma NUM78X2171 : 121665942 = 2 * 60832969 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
