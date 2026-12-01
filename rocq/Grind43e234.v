Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 309). *)
Lemma NUM75X2364 : 202363613 = 202363612 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
