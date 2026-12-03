Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 688). *)
Lemma NUM78X3835 : 279428305 = 279428307 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
