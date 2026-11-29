Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 63). *)
Lemma NUM67X210 : 71045852 = 2 * 35522924 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
