Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 662). *)
Lemma NUM78X519 : 319405510 = S 319405509.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
