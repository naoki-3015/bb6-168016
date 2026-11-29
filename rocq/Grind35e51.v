Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 55). *)
Lemma NUM67X308 : 142091710 = 2 * 71045853 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
