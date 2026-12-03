Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 946). *)
Lemma NUM78X1797 : 76714665 = 76714667 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
