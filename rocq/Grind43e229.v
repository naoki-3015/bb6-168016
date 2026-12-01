Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 304). *)
Lemma NUM75X1755 : 205133012 = S 205133011.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
