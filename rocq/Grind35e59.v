Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 62). *)
Lemma NUM67X208 : 71045852 = 71045853 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
