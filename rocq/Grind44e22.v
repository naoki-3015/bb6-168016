Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 118). *)
Lemma NUM76X831 : 3515365820 = S 3515365819.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
