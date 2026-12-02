Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 318). *)
Lemma NUM76X389 : 51407488 = 51407490 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
