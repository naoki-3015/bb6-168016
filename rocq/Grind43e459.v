Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 511). *)
Lemma NUM75X2352 : 51104429 = S 51104428.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
