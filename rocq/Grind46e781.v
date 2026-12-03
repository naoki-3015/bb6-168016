Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 718). *)
Lemma NUM78X2775 : 247525667 = 247525669 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
