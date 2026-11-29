Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 32). *)
Lemma NUM66X253 : 203670305 = 203670307 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
