Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 840). *)
Lemma NUM78X2169 : 121665942 = 121665943 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
