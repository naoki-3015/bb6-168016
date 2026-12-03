Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 689). *)
Lemma NUM78X3840 : 279428303 = 279428305 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
