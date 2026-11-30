Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 133). *)
Lemma NUM72X544 : 553105755 = S 553105754.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
