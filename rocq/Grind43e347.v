Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 410). *)
Lemma NUM75X1823 : 96445693 = 96445695 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
