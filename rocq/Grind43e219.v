Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 296). *)
Lemma NUM75X1733 : 247732367 = 247732366 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
