Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 720). *)
Lemma NUM78X1949 : 246371168 = S 246371167.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
