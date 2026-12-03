Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 781). *)
Lemma NUM78X4460 : 183666158 = 183666160 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
