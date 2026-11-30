Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 254). *)
Lemma NUM72X888 : 46102011 = S 46102010.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
