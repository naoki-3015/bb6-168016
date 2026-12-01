Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 444). *)
Lemma NUM75X1335 : 82044259 = 2 * 13884365 + 54275529.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
