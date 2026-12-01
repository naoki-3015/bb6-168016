Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 294). *)
Lemma NUM75X2013 : 260327112 = 260327114 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
