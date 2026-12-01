Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 293). *)
Lemma NUM75X2012 : 260327114 = 260327116 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
