Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 16). *)
Lemma NUM65X14 : 373205295 = S 373205294.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
