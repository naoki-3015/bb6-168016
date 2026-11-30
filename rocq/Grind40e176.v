Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 257). *)
Lemma NUM72X880 : 46102010 = S 46102009.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
