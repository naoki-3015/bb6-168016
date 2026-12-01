Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 305). *)
Lemma NUM75X667 : 203080047 = 203080049 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
