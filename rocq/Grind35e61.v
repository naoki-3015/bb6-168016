Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 64). *)
Lemma NUM67X212 : 71045852 = S 71045851.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
