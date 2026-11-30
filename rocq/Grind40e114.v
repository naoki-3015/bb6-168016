Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 200). *)
Lemma NUM72X1159 : 108057427 = S 108057426.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
