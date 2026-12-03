Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 602). *)
Lemma NUM78X3094 : 511824021 = 511824023 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
