Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 641). *)
Lemma NUM78X4481 : 362533756 = S 362533755.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
